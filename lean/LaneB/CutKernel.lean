import LaneB.Contour
import LaneB.KernelBounds
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open ComplexConjugate

def modulate (w : ℝ) (z : ℂ) := cutKernel z * Complex.exp (Complex.I*z*w)

theorem modulate_diff (w : ℝ) : Differentiable ℂ (modulate w) :=
  cutKernel_differentiable.mul (by fun_prop)

theorem phase_norm (t w : ℝ) : ‖Complex.exp (Complex.I*t*w)‖ = 1 := by
  rw [Complex.norm_exp]
  simp

theorem modulate_shift (w x y : ℝ) :
    modulate w (x+y*Complex.I) =
      (Real.exp (-y*w) : ℂ) * (cutKernel (x+y*Complex.I) * Complex.exp (Complex.I*x*w)) := by
  have he : Complex.I * ((x:ℂ)+y*Complex.I) * w =
      ((-y*w : ℝ) : ℂ) + Complex.I * x * w := by
    rw [Complex.ofReal_mul,Complex.ofReal_neg]
    linear_combination (y:ℂ) * w * Complex.I_sq
  rw [modulate, he, Complex.exp_add, Complex.ofReal_exp, mul_left_comm]

theorem modulate_norm (w x y : ℝ) :
    ‖modulate w (x+y*Complex.I)‖ = Real.exp (-y*w) * ‖cutKernel (x+y*Complex.I)‖ := by
  rw [modulate_shift,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,
    norm_mul,phase_norm,mul_one]

theorem modulate_int (w : ℝ) {y : ℝ} (hy : |y| ≤ 1/2) :
    Integrable (fun x : ℝ => modulate w (x+y*Complex.I)) := by
  have hc := (modulate_diff w).continuous
  apply (integrable_norm_iff (by fun_prop)).mp
  simp_rw [modulate_norm]
  exact (cutKernel_int hy).norm.const_mul _

theorem modulate_bound (w x : ℝ) {y : ℝ} (hy : |y| ≤ 1/2) :
    ‖modulate w (x+y*Complex.I)‖ ≤
      (Real.exp (|w|+2)/normalizer) * Real.exp (-|x|) := by
  rw [modulate_norm]
  apply (mul_le_mul_of_nonneg_left (cutKernel_bound x hy) (Real.exp_pos _).le).trans
  rw [← mul_div_assoc,div_mul_eq_mul_div,← Real.exp_add,← Real.exp_add]
  apply div_le_div_of_nonneg_right _ normalizer_pos.le
  rw [Real.exp_le_exp]
  have hf : -y*w ≤ |w| :=
    (le_abs_self _).trans (by rw [abs_mul,abs_neg]; exact mul_le_of_le_one_left (abs_nonneg _) (by linarith))
  nlinarith [sq_nonneg (|x|-4),sq_abs x]

theorem cut_shift {b : ℝ} (hb : |b| ≤ 1/2) (w : ℝ) :
    (∫ t : ℝ, cutKernel (t+b*Complex.I) * Complex.exp (Complex.I*t*w)) =
    (Real.exp (b*w) : ℂ) * cutFreq w := by
  have hi : Integrable (fun t : ℝ => modulate w t) := by
    simpa using modulate_int w (y := 0) (by norm_num)
  have he := horizontal_shift (modulate w) b (modulate_diff w) hi (modulate_int w hb)
    (fun T => (Real.exp (|w|+2)/normalizer) * Real.exp (-T))
    (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (Real.exp (|w|+2)/normalizer))
    (fun T y hy => modulate_bound w T ((show |y| ≤ |b| by
      simpa using Set.abs_sub_left_of_mem_uIcc hy).trans hb))
  simp_rw [modulate_shift] at he
  rw [integral_const_mul] at he
  change _ = (Real.exp (b*w) : ℂ) * (∫ t : ℝ, modulate w t)
  rw [← he, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,neg_mul,
    add_neg_cancel,Real.exp_zero,Complex.ofReal_one,one_mul]

theorem cut_kernel (w : ℝ) : (∫ t : ℝ, cutKernel ((t : ℂ) + Complex.I/2) *
    Complex.exp (Complex.I*t*w)) = Real.exp (w/2) * cutFreq w := by
  simpa [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc] using cut_shift (b := 1/2) (by norm_num) w

theorem cut_mass_shift : (∫ t : ℝ, cutKernel ((t:ℂ)+Complex.I/2)) = 1 := by
  simpa [cutFreq_zero] using cut_kernel 0

theorem cut_real (w : ℝ) : conj (cutFreq w) = cutFreq w := by
  conv_rhs => rw [← cutFreq_even w]
  unfold cutFreq
  rw [← integral_conj]
  simp [cutKernel_real,← Complex.exp_conj,← Complex.cosh_conj]

theorem cutA_odd (w : ℝ) : cutA (-w) = -cutA w := by
  rw [cutA,cutA,cutFreq_even,Complex.ofReal_neg,div_neg]

theorem cutA_real (w : ℝ) : conj (cutA w) = cutA w := by simp [cutA,cut_real]

theorem cutA_zero : cutA 0 = 0 := by simp [cutA]

theorem cutB_zero : cutB 0 = -1/2 := by simp [cutB]

end TwoD.B
