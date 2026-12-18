import LaneD.Average
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {S : Type} [Fintype S] [DecidableEq S] {e : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 600000

theorem bath_diff (β a κ : ℝ) (H : Alg e) (F : Tests e) (X : Alg e) :
    bath (surplus a β κ) H F X = bath (fun w => κ*daviesRate β w) H F X -
      comparison a β κ • bath (lineRate a β) H F X := by
  simp only [bath,surplus,sub_smul,mul_smul,Finset.smul_sum,Finset.sum_sub_distrib]

theorem davies_floor {H : Alg e} (hh : H.IsHermitian) {μ : Measure (Rotations H)}
    (hμ : HaarLaw H μ) {β a κ : ℝ} (hb : 0 < β) (ha : 0 < a) (hk : 0 < κ) (F : Tests e)
    {M : Alg e → Alg e} (hm : Markov M) (hs : GibbsStationary β H M) :
    let L := fun X => davies κ β H F X + M X
    Markov L ∧ GibbsStationary β H L ∧
      AveragedFloor (.linewidth a ha) (comparison a β κ) β H F L μ := by
  let := config_ne e
  rw [davies_eq hk]
  intro L
  let r := fun w => κ*daviesRate β w
  have hr (w : ℝ) : 0 ≤ r w := by unfold r daviesRate; positivity
  have he (w : ℝ) : r w = Real.exp (-β*w)*r (-w) := by
    unfold r
    rw [davies_flip β w]
    ring
  refine ⟨markov_add (bath_markov r hr H F) hm,
    stationary_add (bath_stationary hh β r he F) hs,?_⟩
  intro X
  rw [average_generator hh hμ hb ha]
  have hd := stationary_dissipation hh hb
    (bath_markov (surplus a β κ) (surplus_nonneg ha hk β) H F)
    (bath_stationary hh β _ (surplus_flip a β κ) F) X
  have hM := stationary_dissipation hh hb hm hs X
  rw [bath_diff] at hd
  unfold L
  simp only [kms,mul_sub,mul_add,mul_smul_comm,trace_add,trace_sub,trace_smul,
    Complex.add_re,Complex.sub_re] at hd hM ⊢
  rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hd
  linarith

theorem corollary35 : Corollary35_statement := by
  intro β a κ hb ha hk L _ e h F H c
  let := config_ne e
  have hh : H.IsHermitian := energy_hermitian h
  obtain ⟨μ,hμ⟩ := haar_exists hh
  refine ⟨μ,hμ,comparison_pos hk a β,?_⟩
  intro B hB M
  have hcond : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      Markov (M t) ∧ GibbsStationary β H (M t) ∧
        AveragedFloor (.linewidth a ha) c β H F (M t) μ := by
    filter_upwards [hB] with t ht
    exact davies_floor hh hμ hb ha hk F ht.1 ht.2
  exact ⟨hcond,fun _ hp => ⟨hp,hcond.mono (fun _ ht => ht.1),
    hcond.mono (fun _ ht => ht.2.1),fun _ _ => hμ.1,fun _ _ => aemeasurable_const,
    F,hcond.mono (fun _ ht => ht.2.2)⟩⟩

end TwoD.D
