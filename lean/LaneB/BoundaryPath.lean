import LaneB.BoundaryStep
import LaneB.Wave
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem inhomogeneous_slope {H : Op ι} (hh : H.IsHermitian)
    {f : ℝ → Op ι} {t : ℝ} {Y : Op ι} (h : HasDerivAt f (Complex.I • Y) t) :
    UpperSlope (fun u => ‖f u‖) t ‖Y - bracket H (f t)‖ := by
  let F := fun u => evolve H (f u) (-(u-t))
  have h1 := (wave_deriv H (-(t-t))).scomp t ((hasDerivAt_id' t).sub_const t).neg
  have h2 := (wave_deriv_neg H (-(t-t))).scomp t ((hasDerivAt_id' t).sub_const t).neg
  have hF : HasDerivAt F (Complex.I • (Y - bracket H (f t))) t := by
    convert! (h1.mul h).mul h2 using 1
    simp only [Function.comp_apply,Pi.mul_apply,Pi.neg_apply,sub_self,neg_zero,wave_zero,
      neg_one_smul,one_mul,mul_one,neg_neg,bracket,neg_mul,mul_smul_comm,smul_mul_assoc,
      ← smul_sub,← smul_neg,← smul_add]
    congr 1
    noncomm_ring
  have e : (fun u => ‖F u‖) = fun u => ‖f u‖ := funext fun _ => evolve_norm hh _ _
  have q := slope_norm hF
  rw [e,norm_smul,Complex.norm_I,one_mul] at q
  exact q

theorem slope_zero_bound {f : ℝ → ℝ} {b C : ℝ} (hb : 0 ≤ b)
    (hf : Continuous f) (h0 : f 0 = 0)
    (hd : ∀ t ∈ Set.Ico 0 b, ∃ v, UpperSlope f t v ∧ v ≤ C) :
    f b ≤ C*b := by
  have he : f b ≤ gronwallBound 0 0 C (b-0) := by
    apply le_gronwallBound_of_liminf_deriv_right_le (f' := fun _ => C)
      hf.continuousOn _ h0.le (by simp) b (Set.right_mem_Icc.mpr hb)
    intro x hx r hr
    obtain ⟨_,⟨g,hg,hg'⟩,hB⟩ := hd x hx
    exact ((hg'.and (hg.eventually (gt_mem_nhds (hB.trans_lt hr)))).mono fun y hy =>
      hy.1.trans_lt hy.2).frequently
  simpa only [gronwallBound_K0,zero_add,sub_zero] using he

variable {τ : Type} [DecidableEq τ]

theorem marked_sum {E : τ → Finset S} {I J : Finset τ} (hi : I ⊆ J)
    {A : τ → Alg d} (h : ∀ i ∈ J, ∀ j ∈ I, j ≠ i → Supported d (E j)ᶜ (A i))
    {b : ℝ} (hb : ∀ i ∈ I, ‖A i-averageOut (E i) (A i)‖ ≤ b) (X : Alg d) :
    ‖marked d E I (bracket (∑ i ∈ J,A i) X) - bracket (∑ i ∈ J,A i) (marked d E I X)‖ ≤
      ∑ i ∈ I,4*b*‖marked d E (I.erase i) X‖ := by
  let r i := marked d E I (bracket (A i) X) - bracket (A i) (marked d E I X)
  have he (Y : Alg d) : bracket (∑ i ∈ J,A i) Y = ∑ i ∈ J,bracket (A i) Y := by
    simp only [bracket,Matrix.sum_mul,Matrix.mul_sum,Finset.sum_sub_distrib]
  have hz : ∑ i ∈ I,r i = ∑ i ∈ J,r i := by
    apply Finset.sum_subset hi
    intro i hi' g
    exact sub_eq_zero.mpr (marked_bracket
      (fun j hj => h i hi' j hj (fun e => g (e ▸ hj))) _)
  rw [he,he,map_sum,← Finset.sum_sub_distrib,← hz]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hg =>
    marked_residual hg (h i (hi hg)) (hb i hg) _)

def jointCost (n : ℕ) (T b : ℝ) := n * (4*b) * T

theorem marked_gain {E : τ → Finset S} {J : Finset τ}
    {f : ℝ → Alg d} {A : ℝ → τ → Alg d} {T b M : ℝ} (hT : 0 ≤ T) (hb : 0 ≤ b)
    (hc : Continuous f) (hm : ∀ t ∈ Set.Icc 0 T, ‖f t‖ ≤ M)
    (h0 : ∀ i ∈ J, Supported d (E i)ᶜ (f 0))
    (hd : ∀ t ∈ Set.Icc 0 T, HasDerivAt f (Complex.I • bracket (∑ i ∈ J,A t i) (f t)) t)
    (hh : ∀ t ∈ Set.Icc 0 T, (∑ i ∈ J,A t i).IsHermitian)
    (ha : ∀ t ∈ Set.Icc 0 T, ∀ i ∈ J, ∀ j ∈ J, j ≠ i → Supported d (E j)ᶜ (A t i))
    (hp : ∀ t ∈ Set.Icc 0 T, ∀ i ∈ J, ‖A t i - averageOut (E i) (A t i)‖ ≤ b)
    (I : Finset τ) (hi : I ⊆ J) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    ‖marked d E I (f t)‖ ≤ jointCost J.card T b ^ I.card * M := by
  let Q := jointCost J.card T b
  have hq : 0 ≤ Q := by unfold Q jointCost; positivity
  have hn : 0 ≤ M := (norm_nonneg _).trans (hm 0 (Set.left_mem_Icc.mpr hT))
  induction I using Finset.strongInductionOn generalizing t with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with he|⟨i,hi'⟩
    · simpa only [he,marked_empty,Finset.card_empty,pow_zero,one_mul] using hm t ht
    let B := 4*b*(Q ^ (I.card-1)*M)
    have hB : 0 ≤ B := by unfold B; positivity
    have h1 : ‖marked d E I (f t)‖ ≤ (I.card*B)*t := by
      apply slope_zero_bound (f := fun u => ‖marked d E I (f u)‖) ht.1
        (((marked d E I).continuous.comp hc).norm) (by rw [marked_zero _ hi' (h0 i (hi hi')),norm_zero])
      intro u hu
      have hu' : u ∈ Set.Icc 0 T := ⟨hu.1,hu.2.le.trans ht.2⟩
      have g : HasDerivAt (fun v => marked d E I (f v))
          (Complex.I • marked d E I (bracket (∑ j ∈ J,A u j) (f u))) u := by
        rw [← map_smul]
        exact ((marked d E I).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u (hd u hu')
      refine ⟨_,inhomogeneous_slope (hh u hu') g,?_⟩
      refine (marked_sum hi (fun j hj k hk => ha u hu' j hj k (hi hk))
        (fun j hj => hp u hu' j (hi hj)) _).trans ?_
      apply le_trans (b := ∑ _ ∈ I,B)
      · apply Finset.sum_le_sum
        intro j hj
        have k := ih (I.erase j) (Finset.erase_ssubset hj)
          (Finset.Subset.trans (Finset.erase_subset _ _) hi) u hu'
        rw [Finset.card_erase_of_mem hj] at k
        exact mul_le_mul_of_nonneg_left k (by positivity)
      · rw [Finset.sum_const,nsmul_eq_mul]
    apply h1.trans
    apply (mul_le_mul (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card hi)) hB) ht.2 ht.1 (by positivity)).trans
    have e : Q ^ I.card = Q ^ (I.card-1) * Q := by
      rw [← pow_succ,Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i,hi'⟩)]
    change _ ≤ Q ^ I.card * M
    rw [e]
    unfold B Q jointCost
    exact le_of_eq (by ring)


end TwoD.B
