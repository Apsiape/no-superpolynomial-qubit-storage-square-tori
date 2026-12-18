import LaneD.Envelope
import LaneD.Harnack
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
noncomputable section
open MeasureTheory Set Filter Topology Real
namespace TwoD.D
set_option maxHeartbeats 500000

/-- Choose a time satisfying any a.e. regularity conditions together with the budget.
The nonnegative entropy bound is needed only at the two ends. -/
theorem budget_time {a b B : ℝ} (hab : a < b) (hb : 0 < B)
    {f I : ℝ → ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (he : f a - f b ≤ B) {p : ℝ → Prop}
    (hd : ∀ᵐ t ∂volume.restrict (Ioo a b), p t ∧ HasDerivAt f (-I t) t) :
    ∃ t ∈ Ioo a b, p t ∧ I t ≤ 2*B/(b-a) := by
  let c := 2*B/(b-a)
  have hg : AbsolutelyContinuousOnInterval (fun t => f t + c*t) a b :=
    hf.add ((LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval).const_mul c)
  by_contra hn
  have hl : f b + c*b ≤ f a + c*a := by
    apply ac_decrease hab.le hg
    filter_upwards [hd,ae_restrict_mem measurableSet_Ioo] with t ht hmem
    intro _
    have ht' : c < I t := lt_of_not_ge (fun le => hn ⟨t,hmem,ht.1,le⟩)
    rw [(ht.2.fun_add ((hasDerivAt_id' t).const_mul c)).deriv]
    linarith
  have hm : c * (b-a) = 2*B := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  linarith

theorem tail_mass :
    Integrable (fun x : ℝ => exp (-|x|)) ∧ (∫ x : ℝ, exp (-|x|)) = 2 := by
  let f := fun x : ℝ => exp (-|x|)
  have h1 : Set.EqOn f exp (Iic 0) := fun x hx => by simp [f,abs_of_nonpos (mem_Iic.mp hx)]
  have h2 : Set.EqOn f (fun x => exp (-x)) (Ioi 0) :=
    fun x hx => by simp [f,abs_of_pos (mem_Ioi.mp hx)]
  have hi : Integrable f := by
    rw [← integrableOn_univ,← Iic_union_Ioi (a := (0:ℝ))]
    exact ((integrableOn_exp_Iic 0).congr_fun h1.symm measurableSet_Iic).union
      ((integrableOn_exp_neg_Ioi 0).congr_fun h2.symm measurableSet_Ioi)
  refine ⟨hi,?_⟩
  change (∫ x, f x) = _
  rw [← integral_add_compl measurableSet_Iic hi,compl_Iic,
    setIntegral_congr_fun measurableSet_Iic h1,setIntegral_congr_fun measurableSet_Ioi h2,
    integral_exp_Iic_zero,integral_exp_neg_Ioi_zero]
  norm_num

theorem damped_cosh (y : ℝ) :
    exp (-(π+1)*|y|) * cosh (π*y) ≤ exp (-|y|) := by
  have hl : cosh (π*y) ≤ exp (π*|y|) := by
    have h₁ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self y) pi_pos.le)
    have h₂ := exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_abs y) pi_pos.le)
    rw [mul_neg] at h₂
    rw [cosh_eq]
    linarith
  refine (mul_le_mul_of_nonneg_left hl (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

/-- A single rotation for the whole line, with an explicit constant. -/
theorem line_selection {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (D : ℝ → Ω → ℝ) {c I : ℝ} (hc : 0 < c) (hi : 0 ≤ I)
    (hd : Integrable (fun p : ℝ × Ω => exp (-(π+1)*|p.1|) * D p.1 p.2) (volume.prod μ))
    (h : ∀ y, c * (∫ ω, D y ω ∂μ) ≤ 2 * cosh (π*y) / π * I) :
    ∃ ω, c * (∫ y : ℝ, exp (-(π+1)*|y|) * D y ω) ≤ 4/π * I := by
  let g := fun y ω => exp (-(π+1)*|y|) * D y ω
  have h' : Integrable (Function.uncurry g) (volume.prod μ) := hd
  obtain ⟨ω,hω⟩ := exists_le_integral h'.integral_prod_right
  refine ⟨ω, (mul_le_mul_of_nonneg_left hω hc.le).trans ?_⟩
  change c * (∫ ω, ∫ y : ℝ, g y ω ∂volume ∂μ) ≤ _
  rw [← integral_integral_swap h',← integral_const_mul]
  have hb := tail_mass.1.const_mul (2/π * I)
  refine (integral_mono (h'.integral_prod_left.const_mul c) hb ?_).trans_eq ?_
  · intro y
    change c * (∫ ω, exp (-(π+1)*|y|) * D y ω ∂μ) ≤ _
    rw [integral_const_mul,mul_left_comm]
    apply (mul_le_mul_of_nonneg_left (h y) (exp_pos _).le).trans
    convert mul_le_mul_of_nonneg_left (damped_cosh y) (show 0 ≤ 2/π * I by positivity) using 1
    ring
  · rw [integral_const_mul,tail_mass.2]
    ring

end TwoD.D
