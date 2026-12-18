import LaneB.CutKernel
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def lineK (y t : ℝ) := cutKernel (t+y*Complex.I)

theorem lineK_cont (y : ℝ) : Continuous (lineK y) := by
  exact cutKernel_differentiable.continuous.comp (by fun_prop : Continuous fun t : ℝ =>
    ((t:ℂ)+y*Complex.I))

theorem lineK_zero (t : ℝ) : lineK 0 t = cutKernel t := by simp [lineK]

theorem lineK_half (t : ℝ) : lineK (1/2) t = cutKernel (t+Complex.I/2) := by
  simp [lineK,div_eq_mul_inv,mul_comm]

theorem first_integrable {y : ℝ} (hy : |y| ≤ 1/2) :
    Integrable (fun t : ℝ => ‖lineK y t‖ * |t|) := by
  have hc := lineK_cont y
  refine (cutKernel_moment hy 1).mono' (by fun_prop) ?_
  filter_upwards with t
  rw [Real.norm_of_nonneg (by positivity),one_mul]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp |t|]) (norm_nonneg _)

def moment (z : ℂ) := cutKernel z * (Complex.I*z)

theorem moment_diff : Differentiable ℂ moment := cutKernel_differentiable.mul (by fun_prop)

theorem moment_le (x : ℝ) {y : ℝ} (hy : |y| ≤ 1/2) :
    ‖moment (x+y*Complex.I)‖ ≤ ‖lineK y x‖ * Real.exp |x| := by
  rw [moment,norm_mul,norm_mul,Complex.norm_I,one_mul]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (norm_nonneg _)
  rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs]
  linarith [Real.add_one_le_exp |x|]

theorem moment_integrable {y : ℝ} (hy : |y| ≤ 1/2) :
    Integrable (fun x : ℝ => moment (x+y*Complex.I)) := by
  have hc := moment_diff.continuous
  refine (cutKernel_moment hy 1).mono' (by fun_prop) ?_
  filter_upwards with x
  rw [one_mul]
  exact moment_le x hy

theorem moment_shift {y : ℝ} (hy : |y| ≤ 1/2) :
    (∫ x : ℝ, moment (x+y*Complex.I)) = 0 := by
  have hi : Integrable (fun t : ℝ => moment t) := by
    simpa using moment_integrable (y := 0) (by norm_num)
  have he : (∫ t : ℝ, moment t) = 0 := by
    have h := integral_neg_eq_self (fun t : ℝ => moment t)
    have hm (t : ℝ) : moment ((↑(-t) : ℂ)) = -moment t := by simp [moment,cutKernel]
    simp only [hm,integral_neg] at h
    exact neg_eq_self.mp (h volume)
  rw [← he]
  refine horizontal_shift moment y moment_diff hi (moment_integrable hy)
    (fun t => (Real.exp 8 / normalizer) * Real.exp (-t))
    (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (Real.exp 8 / normalizer)) ?_
  intro T b hb
  have h : |b| ≤ 1/2 := (show |b| ≤ |y| by simpa using Set.abs_sub_left_of_mem_uIcc hb).trans hy
  apply (moment_le T h).trans
  apply (mul_le_mul_of_nonneg_right (cutKernel_bound T h) (Real.exp_pos _).le).trans
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← Real.exp_add,← Real.exp_add]
  apply div_le_div_of_nonneg_right _ normalizer_pos.le
  rw [Real.exp_le_exp]
  nlinarith [sq_abs T,sq_nonneg (|T|-8)]

theorem lineK_mass {y : ℝ} (hy : |y| ≤ 1/2) : (∫ t : ℝ, lineK y t) = 1 := by
  simpa [lineK,cutFreq_zero] using cut_shift hy 0

theorem lineK_first {y : ℝ} (hy : |y| ≤ 1/2) :
    (∫ t : ℝ, lineK y t * (Complex.I*t)) = y := by
  have he (t : ℝ) : lineK y t * (Complex.I*t) =
      moment (t+y*Complex.I) + lineK y t * y := by
    rw [moment,lineK,mul_add,← mul_assoc Complex.I]
    have hf : Complex.I * (y:ℂ) * Complex.I = -y := by
      rw [mul_right_comm,Complex.I_mul_I,neg_one_mul]
    rw [hf]; ring
  simp_rw [he]
  rw [integral_add (moment_integrable hy) ((show Integrable (lineK y) volume by exact cutKernel_int hy).mul_const (y:ℂ)),
    moment_shift hy, integral_mul_const, lineK_mass hy,zero_add,one_mul]

end TwoD.B
