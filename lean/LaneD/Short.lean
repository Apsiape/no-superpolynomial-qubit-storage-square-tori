import LaneD.Gaussian
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

open TwoD.A

def shortCost (s b L : ℝ) :=
  (2 * (radius 2 * L^2 + Real.exp (1+b^2)) / s) ^ ((2*s)⁻¹)

theorem shortCost_pos {s : ℝ} (hs : 0 < s) (b L : ℝ) : 0 < shortCost s b L := by
  have := radius_pos (show (0:ℝ)<2 by norm_num)
  unfold shortCost
  positivity

theorem unscale_modSq {s E M v b X : ℝ} (hs : 0 < s) (he : 0 < E)
    (hm : 0 ≤ M) (hx : 0 ≤ X)
    (h : Real.exp (2 * (s^2 - (v-v)^2 - (Real.log E + b*|v|)*s)) * X^2 ≤ M) :
    X ^ s⁻¹ ≤ M ^ ((2*s)⁻¹) * Real.exp (b*|v|) * E := by
  have h1 : X^2 ≤ M * Real.exp ((Real.log E + b*|v|)*(2*s)) := by
    rw [← neg_neg (2 * (s^2 - (v-v)^2 - (Real.log E + b*|v|)*s)),Real.exp_neg] at h
    rw [inv_mul_le_iff₀ (Real.exp_pos _),mul_comm _ M] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg s])) hm)
  have h2 := Real.rpow_le_rpow (sq_nonneg X) h1 (by positivity : 0 ≤ (2*s)⁻¹)
  rw [Real.mul_rpow hm (Real.exp_pos _).le,← Real.rpow_two,← Real.rpow_mul hx,
    show (2:ℝ)*(2*s)⁻¹ = s⁻¹ by field_simp,← Real.exp_mul,mul_inv_cancel_right₀
      (by positivity : 2*s ≠ 0),Real.exp_add,Real.exp_log he] at h2
  exact h2.trans_eq (by ring)

/-- L² data on the middle line, uniform data at zero. The exponent 1/s
on the tested error is chosen for direct integration over the observations. -/
theorem short_interpolate {f : ℂ → ℂ} (hf : OnStrip 0 (1/2) f)
    {s b L : ℝ} (hs : 0 < s) (hs' : s ≤ 1/4) (hb : 0 ≤ b)
    (hl : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ L) {R : ℝ → ℝ}
    (hr : ∀ y, ‖f (vertical (1/2) y)‖^2 ≤ R y)
    (hi : Integrable (fun y => Real.exp (-b*|y|)*R y)) (v : ℝ) :
    ‖f (vertical s v)‖ ^ s⁻¹ ≤ shortCost s b L * Real.exp (b*|v|) *
      ∫ y : ℝ, Real.exp (-b*|y|)*R y := by
  let J := ∫ y : ℝ, Real.exp (-b*|y|)*R y
  have hj : 0 ≤ J := integral_nonneg fun y =>
    mul_nonneg (Real.exp_pos _).le ((sq_nonneg _).trans (hr y))
  let C := radius 2 * L^2 + Real.exp (1+b^2)
  have h₀ : 0 ≤ radius 2 * L^2 := mul_nonneg (radius_pos (by norm_num)).le (sq_nonneg _)
  have hc : 0 < C := add_pos_of_nonneg_of_pos h₀ (Real.exp_pos _)
  have hK := mul_pos (shortCost_pos hs b L) (Real.exp_pos (b*|v|))
  apply (div_le_iff₀' hK).mp
  refine le_of_forall_gt_imp_ge_of_dense fun E hE => ?_
  have he := hj.trans_lt hE
  let d := Real.log E + b*|v|
  have h1 := modSq_left hf v d hl
  have h2 := modSq_right hf v hb he hr hi hE.le
  have h := strip_l1 (modSq_strip hf v d) hc hs hs'
    ⟨h1.1,h1.2.trans (le_add_of_nonneg_right (Real.exp_pos _).le)⟩
    ⟨h2.1,h2.2.trans (le_add_of_nonneg_left h₀)⟩
    (modSq_int hf v d hs.le (by linarith)) v
  rw [modSq_norm,vertical_re,vertical_im] at h
  exact (div_le_iff₀' hK).mpr (unscale_modSq hs he (by positivity) (norm_nonneg _) h)

end TwoD.D
