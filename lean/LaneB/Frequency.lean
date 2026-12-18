import LaneB.FirstMoment
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def osc (w t : ℝ) := Complex.exp (Complex.I*t*w)

def primitive (w t : ℝ) := ∫ u : ℝ in 0..t, Complex.I * osc w u

theorem osc_deriv (w s : ℝ) :
    HasDerivAt (osc w) ((Complex.I * osc w s) * w) s := by
  have hi : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
  have hf := ((hi.const_mul Complex.I).mul_const (w:ℂ)).cexp
  convert! hf using 1
  unfold osc
  ring

theorem primitive_mul (w t : ℝ) : primitive w t * w = osc w t - 1 := by
  have he : Continuous (fun u => Complex.I * osc w u * w) := by unfold osc; fun_prop
  rw [primitive, ← intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => osc_deriv w s)
      (he.intervalIntegrable _ _)]
  simp [osc]

theorem primitive_zero (t : ℝ) : primitive 0 t = Complex.I*t := by
  simp [primitive,osc,Complex.real_smul,mul_comm]

def symbol (y w : ℝ) : ℂ := ∫ t : ℝ, lineK y t * primitive w t

theorem symbol_zero {y : ℝ} (h : |y| ≤ 1/2) : symbol y 0 = y := by
  simpa [symbol,primitive_zero] using lineK_first h

theorem symbol_mul {y : ℝ} (hy : |y| ≤ 1/2) (w : ℝ) :
    symbol y w * w = Real.exp (y*w) * cutFreq w - 1 := by
  have hi : Integrable (fun t : ℝ => lineK y t * osc w t) := by
    have hc := lineK_cont y
    apply (integrable_norm_iff (by unfold osc; fun_prop)).mp
    simp only [norm_mul,osc,phase_norm,mul_one]
    exact (show Integrable (lineK y) volume by exact cutKernel_int hy).norm
  rw [symbol, ← integral_mul_const]
  simp_rw [mul_assoc _ (primitive w _),primitive_mul,mul_sub,mul_one]
  rw [integral_sub hi (show Integrable (lineK y) volume by exact cutKernel_int hy), lineK_mass hy]
  exact congrArg (fun z => z - 1) (cut_shift hy w)

theorem symbol_A (w : ℝ) : symbol 0 w = cutA w := by
  by_cases h : w = 0
  · subst w; rw [symbol_zero (by norm_num),cutA_zero,Complex.ofReal_zero]
  rw [cutA,eq_div_iff (Complex.ofReal_ne_zero.mpr h),symbol_mul (by norm_num)]
  simp

theorem symbol_B (w : ℝ) : -symbol (1/2) w = cutB w := by
  by_cases h : w = 0
  · subst w; rw [symbol_zero (by norm_num),cutB_zero]; push_cast; ring
  rw [cutB,ite_eq_right h,eq_div_iff (Complex.ofReal_ne_zero.mpr h),neg_mul,symbol_mul (by norm_num)]
  rw [show (1:ℝ)/2*w = w/2 by ring]; ring

theorem symbol_cancel (w : ℝ) :
    cutA w + Real.exp (-w/2) * cutB w =
      if w = 0 then -1/2 else ((Real.exp (-w/2) : ℂ)-1)/w := by
  by_cases h : w = 0
  · subst w; simp [cutA_zero,cutB_zero]
  have he : (Real.exp (-w/2):ℂ) * Real.exp (w/2) = 1 := by
    rw [← Complex.ofReal_mul,← Real.exp_add,neg_div,neg_add_cancel,
      Real.exp_zero,Complex.ofReal_one]
  rw [ite_eq_right h,cutA,cutB,ite_eq_right h,← mul_div_assoc,← add_div]
  congr 1
  linear_combination -cutFreq w * he

end TwoD.B
