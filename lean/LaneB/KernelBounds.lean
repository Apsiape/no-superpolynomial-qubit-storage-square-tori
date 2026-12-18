import Foundation
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def normalizer : ℝ := ∫ t : ℝ, Real.exp (-Real.cosh t)

theorem cosh_lower (x : ℝ) : x^2/4 ≤ Real.cosh x := by
  have h := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) 2
  norm_num [Nat.factorial, sq_abs] at h
  have he : Real.cosh |x| = Real.cosh x := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx,Real.cosh_neg]
  rw [← he,Real.cosh_eq]
  linarith [Real.exp_pos (-|x|)]

theorem cos_lower {y : ℝ} (hy : |y| ≤ 1/2) : 1/2 ≤ Real.cos y := by
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg y)
    (show Real.pi/3 ≤ Real.pi by linarith [Real.pi_pos])
    (by linarith [Real.pi_gt_three])
  rw [Real.cos_pi_div_three] at hc
  rcases le_total 0 y with h|h
  · rwa [abs_of_nonneg h] at hc
  · rwa [abs_of_nonpos h,Real.cos_neg] at hc

theorem raw_int : Integrable (fun x : ℝ => Real.exp (-Real.cosh x)) := by
  refine (integrable_exp_neg_mul_sq (b := 1/4) (by norm_num)).mono' (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  linarith [cosh_lower x]

theorem normalizer_pos : 0 < normalizer :=
  integral_pos_of_integrable_nonneg_nonzero (by fun_prop) raw_int
    (fun _ => (Real.exp_pos _).le) (x := 0) (Real.exp_ne_zero _)

theorem cutKernel_real (x : ℝ) :
    cutKernel x = (↑(Real.exp (-Real.cosh x) / normalizer) : ℂ) := by
  simp [cutKernel,normalizer]

theorem cutKernel_differentiable : Differentiable ℂ cutKernel := by
  unfold cutKernel Complex.cosh
  fun_prop

theorem cutKernel_norm (x y : ℝ) :
    ‖cutKernel (x + y*Complex.I)‖ = Real.exp (-(Real.cosh x * Real.cos y))/normalizer := by
  have hp := normalizer_pos
  change ‖Complex.exp (-Complex.cosh (x+y*Complex.I)) / (normalizer : ℂ)‖ = _
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hp.le, Complex.norm_exp,
    Complex.neg_re,Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I]
  simp
  rw [← Complex.ofReal_cos,Complex.ofReal_re]

theorem cutKernel_bound (x : ℝ) {y : ℝ} (hy : |y| ≤ 1/2) :
    ‖cutKernel (x+y*Complex.I)‖ ≤ Real.exp (-(1/8)*x^2) / normalizer := by
  rw [cutKernel_norm]
  apply div_le_div_of_nonneg_right _ normalizer_pos.le
  rw [Real.exp_le_exp]
  linarith [mul_le_mul (cosh_lower x) (cos_lower hy) (by norm_num)
    (Real.cosh_pos x).le]

theorem cutKernel_moment {y : ℝ} (hy : |y| ≤ 1/2) (q : ℝ) :
    Integrable (fun x : ℝ => ‖cutKernel (x+y*Complex.I)‖ * Real.exp (q*|x|)) := by
  have hc := cutKernel_differentiable.continuous
  have hi := (integrable_exp_neg_mul_sq (b := 1/16) (by norm_num)).const_mul
    (Real.exp (4*q^2) / normalizer)
  apply hi.mono' (by fun_prop)
  filter_upwards with x
  rw [Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_right (cutKernel_bound x hy) (Real.exp_pos _).le).trans
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← Real.exp_add,← Real.exp_add]
  apply div_le_div_of_nonneg_right _ normalizer_pos.le
  rw [Real.exp_le_exp]
  have h := sq_nonneg (|x| - 8*q)
  nlinarith [sq_abs x]

theorem cutKernel_int {y : ℝ} (hy : |y| ≤ 1/2) :
    Integrable (fun x : ℝ => cutKernel (x+y*Complex.I)) := by
  have hc := cutKernel_differentiable.continuous
  exact (integrable_norm_iff (by fun_prop)).mp (by simpa using cutKernel_moment hy 0)

theorem cutKernel_mass : (∫ x : ℝ, cutKernel x) = 1 := by
  simp_rw [cutKernel_real]
  rw [integral_complex_ofReal, integral_div]
  change (↑(normalizer / normalizer) : ℂ) = 1
  rw [div_self normalizer_pos.ne', Complex.ofReal_one]

theorem cutFreq_zero : cutFreq 0 = 1 := by simp [cutFreq,cutKernel_mass]

theorem cutFreq_even (w : ℝ) : cutFreq (-w) = cutFreq w := by
  unfold cutFreq
  rw [← integral_neg_eq_self (fun t : ℝ => cutKernel t * Complex.exp (Complex.I*t*w))]
  simp [cutKernel]

end TwoD.B
