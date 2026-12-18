import LaneB.EchoScale
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.Schwarz
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem majorant (x y : ℝ) (hx : |x| ≤ Real.pi/4) (hy : |y| ≤ 1/4) :
    0 < Real.cos (x+y) := by
  rw [abs_le] at hx hy
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_gt_three]⟩

def middle (z : ℂ) : ℂ := z * (1/2 - z)

def barrier (z : ℂ) : ℂ := Complex.cos (z - 1/4) * (middle z).sqrt

theorem middle_re (z : ℂ) : (middle z).re = z.re * (1/2 - z.re) + z.im^2 := by
  simp [middle,Complex.mul_re,pow_two]

theorem middle_nn {z : ℂ} (h : z.re ∈ Set.Icc 0 (1/2)) : 0 ≤ (middle z).re := by
  rw [middle_re]
  exact add_nonneg (mul_nonneg h.1 (sub_nonneg.mpr h.2)) (sq_nonneg _)

theorem barrier_diff {z : ℂ} (h : z.re ∈ Set.Ioo 0 (1/2)) : DifferentiableAt ℂ barrier z := by
  have he : middle z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff,middle_re]
    exact Or.inl (add_pos_of_pos_of_nonneg (mul_pos h.1 (sub_pos.mpr h.2)) (sq_nonneg _))
  have hd : DifferentiableAt ℂ middle z := by unfold middle; fun_prop
  exact DifferentiableAt.mul (by fun_prop) ((Complex.differentiableAt_sqrt he).comp z hd)

theorem barrier_cont {z : ℂ} (h : z.re ∈ Set.Icc 0 (1/2)) : ContinuousAt barrier z := by
  have hc : ContinuousAt middle z := by unfold middle; fun_prop
  exact ContinuousAt.mul (by fun_prop) ((Complex.continuousAt_sqrt (Or.inl (middle_nn h))).comp hc)

theorem sqrt_real (z : ℂ) : z.sqrt.re = Real.sqrt ((‖z‖+z.re)/2) := by
  rw [Complex.sqrt_eq_real_add_ite]
  split <;> simp

theorem sqrt_imag (z : ℂ) : |z.sqrt.im| = Real.sqrt ((‖z‖-z.re)/2) := by
  rw [Complex.sqrt_eq_real_add_ite]
  split <;> simp <;> positivity

theorem sqrt_bounds {z : ℂ} (h : 0 ≤ z.re) :
    |z.sqrt.im| ≤ z.sqrt.re ∧ Real.sqrt ‖z‖ / 2 ≤ z.sqrt.re ∧ ‖z.sqrt‖ ≤ 2*Real.sqrt ‖z‖ := by
  have hi : |z.sqrt.im| ≤ z.sqrt.re := by
    rw [sqrt_real,sqrt_imag]
    exact Real.sqrt_le_sqrt (by linarith)
  have hr : z.sqrt.re ≤ Real.sqrt ‖z‖ := by
    rw [sqrt_real]
    exact Real.sqrt_le_sqrt (by linarith [Complex.re_le_norm z])
  refine ⟨hi,?_,?_⟩
  · rw [sqrt_real]
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [div_pow,Real.sq_sqrt (norm_nonneg _),Real.sq_sqrt (by positivity)]
    linarith [norm_nonneg z]
  · apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [abs_of_nonneg ((abs_nonneg _).trans hi)]
    linarith

theorem sinh_bound (x : ℝ) : |Real.sinh x| ≤ Real.cosh x := by
  rw [Real.sinh_eq,Real.cosh_eq,abs_le]
  constructor <;> linarith [Real.exp_pos x, Real.exp_pos (-x)]

theorem cosine_parts (z : ℂ) :
    (Complex.cos z).re = Real.cos z.re * Real.cosh z.im ∧
    (Complex.cos z).im = -(Real.sin z.re * Real.sinh z.im) := by
  rw [Complex.cos_eq]
  rw [← Complex.ofReal_cos,← Complex.ofReal_sin,← Complex.ofReal_sinh,← Complex.ofReal_cosh]
  simp only [← Complex.ofReal_mul,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,
    sub_zero,zero_sub,add_zero,and_self]

theorem cosine_bounds {z : ℂ} (h : |z.re| ≤ 1/4) :
    Real.cosh z.im / 2 ≤ (Complex.cos z).re ∧
      |(Complex.cos z).im| ≤ Real.cosh z.im / 4 ∧ ‖Complex.cos z‖ ≤ 2*Real.cosh z.im := by
  have h0 := Real.cosh_pos z.im
  have hr : Real.cosh z.im / 2 ≤ (Complex.cos z).re := by
    rw [(cosine_parts _).1]
    nlinarith [cos_lower (y := z.re) (by linarith)]
  have hi : |(Complex.cos z).im| ≤ Real.cosh z.im / 4 := by
    rw [(cosine_parts _).2,abs_neg,abs_mul]
    linarith [mul_le_mul (Real.abs_sin_le_abs.trans h) (sinh_bound z.im) (abs_nonneg _) (by norm_num)]
  refine ⟨hr,hi,(Complex.norm_le_abs_re_add_abs_im _).trans ?_⟩
  rw [abs_of_nonneg (by linarith : 0 ≤ (Complex.cos z).re),(cosine_parts _).1]
  nlinarith [Real.cos_le_one z.re]

end TwoD.B
