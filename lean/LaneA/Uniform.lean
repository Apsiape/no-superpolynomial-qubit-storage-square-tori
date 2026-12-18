import LaneA.Laplace
import LaneA.Compact
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 155000


open Real

theorem wave_norm (a w x : ℝ) : ‖wave a w x‖ = exp (-a*x^2) := by
  rw [wave,Complex.norm_exp]
  congr 1
  simp [pow_two]

theorem scan_cont {C a : ℝ} (ha : 0 < a) {g : ℝ → ℂ} (hc : Continuous g)
    (hg : ∀ x, ‖g x‖ ≤ C * exp (C * |x|)) (w : ℝ) :
    Continuous (fun t => scan a g t w) := by
  have hd := (lap_diff ha hc hg).continuous
  simp only [scan_eq]
  fun_prop

theorem scan_pos {r : ℝ} (hr : 0 < r) {a C : ℝ} (ha : 0 < a) {g : C(ℝ, ℂ)} (hg : g ∈ tests C) (w : ℝ) :
    0 < ∫ t in Icc (-1:ℝ) 1, ‖scan a g t w‖^r := by
  have hc := scan_cont ha g.continuous hg.1 w
  let f := fun t => ‖scan a g t w‖^r
  have he : ∃ t ∈ Ioo (-1:ℝ) 1, scan a g t w ≠ 0 := by
    by_contra! h
    simp only [scan_eq,mul_eq_zero,Complex.exp_ne_zero,false_or] at h
    have hz : ⇑g = 0 := lap_affine ha g.continuous hg.1 (-Complex.I*w) (2*a)
      (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ha.ne')) h
    have h0 := hg.2.1
    rw [hz] at h0
    norm_num at h0
  obtain ⟨t,ht,hn⟩ := he
  apply (setIntegral_pos_iff_support_of_nonneg_ae (f := f) (Eventually.of_forall
    fun _ => Real.rpow_nonneg (norm_nonneg _) _) ((hc.norm.rpow_const (p := r) (fun _ => Or.inr hr.le)).continuousOn.integrableOn_Icc)).mpr
  have hn' : t ∈ Function.support f := (Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) r).ne'
  have ho := (hc.norm.rpow_const (p := r) (fun _ => Or.inr hr.le)).isOpen_support
  exact (IsOpen.measure_pos volume (ho.inter isOpen_Ioo) ⟨t,hn',ht⟩).trans_le
    (measure_mono (inter_subset_inter_right _ Ioo_subset_Icc_self))

theorem wave_bound {a C : ℝ} (hC : 0 ≤ C) {g : ℝ → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ C * exp (C * |x|)) (w : ℝ) {t : ℝ} (ht : t ∈ Icc (-1:ℝ) 1)
    (x : ℝ) : ‖wave a w x * g (t+x)‖ ≤ C * exp C * envelope a C x := by
  rw [norm_mul,wave_norm]
  apply (mul_le_mul_of_nonneg_left (hg _) (exp_pos _).le).trans
  have he : |t+x| ≤ 1 + |x| := (abs_add_le _ _).trans (by gcongr; exact abs_le.mpr ht)
  calc
    _ ≤ exp (-a*x^2) * (C * exp (C * (1+|x|))) := by gcongr
    _ = _ := by rw [envelope,mul_add,mul_one,Real.exp_add,Real.exp_add]; ring

theorem observe_uniform {r : ℝ} (hr : 0 < r) (a C W : ℝ) (ha : 0 < a) (hC : 0 ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g ∈ family C, ∀ w ∈ Icc (-W) W,
      ε ≤ ∫ t in Icc (-1:ℝ) 1, ‖scan a g t w‖^r := by
  let s : Set (C(ℝ, ℂ) × ℝ) := tests C ×ˢ Icc (-W) W
  let F (p : C(ℝ, ℂ) × ℝ) (t : ℝ) (x : ℝ) := wave a p.2 x * p.1 (t+x)
  let B (x : ℝ) := C * exp C * envelope a C x
  have hB : Integrable B := (envelope_int ha C).const_mul _
  have hi (p) (t : ℝ) : Continuous (F p t) := by
    have hc := p.1.continuous
    unfold F wave
    fun_prop
  have hf (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      ContinuousOn (fun p : C(ℝ, ℂ) × ℝ => scan a p.1 t p.2) s := by
    apply continuousOn_of_dominated (F := fun p => F p t) (bound := B)
      (fun p _ => (hi p t).aestronglyMeasurable) _ hB
    · apply Eventually.of_forall
      intro x
      have he : Continuous (fun p : C(ℝ, ℂ) × ℝ => p.1 (t+x)) :=
        (continuous_eval_const _).comp continuous_fst
      exact (Continuous.mul (by unfold wave; fun_prop) he).continuousOn
    intro p hp
    exact Eventually.of_forall (wave_bound hC hp.1.1 p.2 ht)
  have hc : ContinuousOn (fun p : C(ℝ, ℂ) × ℝ =>
      ∫ t in Icc (-1:ℝ) 1, ‖scan a p.1 t p.2‖^r) s := by
    refine continuousOn_of_dominated (bound := fun _ => (∫ x, B x)^r)
      (fun p hp => ((scan_cont ha p.1.continuous hp.1.1 p.2).norm.rpow_const (p := r) (fun _ => Or.inr hr.le)).aestronglyMeasurable)
      ?_ (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)) ?_
    · intro p hp
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) r)]
      exact Real.rpow_le_rpow (norm_nonneg _) (norm_integral_le_of_norm_le hB
        (Eventually.of_forall (wave_bound hC hp.1.1 p.2 ht))) hr.le
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact (hf t ht).norm.rpow_const (fun _ _ => Or.inr hr.le)
  obtain ⟨ε,he,hl⟩ := ((tests_compact C).prod isCompact_Icc).exists_forall_le' hc
    (fun p hp => scan_pos (by assumption) ha hp.1 p.2)
  refine ⟨ε,he,fun g hg w hw => ?_⟩
  have hg' := (family_equicont (g := fun _ : Unit => g) (fun _ => hg)).continuous ()
  exact hl (⟨g,hg'⟩,w) ⟨hg,hw⟩

theorem observe (a C : ℝ) (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : ℝ → ℂ, Differentiable ℝ g →
      (∀ t, ‖g t‖ + ‖deriv g t‖ ≤ C * exp (C * |t|)) → 1/2 ≤ ‖g 0‖ →
      ε ≤ ∫ t in Icc (-1:ℝ) 1, ‖smear g a t 0‖^2 := by
  by_cases hC : 0 ≤ C
  · obtain ⟨ε,hε,h⟩ := observe_uniform (by norm_num : (0:ℝ)<2) (1/(4*a)) C 0 (by positivity) hC
    refine ⟨ε,hε,fun g hd hg h0 => ?_⟩
    simp only [smear_eq]
    simpa only [Real.rpow_two] using h g (family_of_deriv hC hd hg h0) 0 (by simp)
  refine ⟨1,one_pos,fun g _ hg _ => ?_⟩
  exact (hC (by simpa using (add_nonneg (norm_nonneg _) (norm_nonneg _)).trans (hg 0))).elim

end TwoD.A

