import LaneB.SplitGauge
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem gauss_real (t : ℝ) :
    Complex.exp (-(t:ℂ)^2) = ↑(Real.exp (-t^2)) := by
  rw [Complex.ofReal_exp]
  push_cast
  rfl

theorem gauss_decay (t : ℝ) : ‖Complex.exp (-(t:ℂ)^2)‖ ≤ 1 := by
  rw [gauss_real,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

theorem gauss_change {t : ℝ} (ht : |t| ≤ 1) :
    ‖Complex.exp (-(t:ℂ)^2) - 1‖ ≤ |t| := by
  rw [gauss_real,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))))]
  nlinarith [Real.add_one_le_exp (-t^2),sq_abs t,abs_nonneg t]

def gaussFactor (v : ℝ) := 2*Real.exp (1/4+v^2/2)

theorem gaussFactor_one (v : ℝ) : 1 ≤ gaussFactor v := by
  unfold gaussFactor
  linarith [Real.one_le_exp_iff.mpr (show 0 ≤ 1/4+v^2/2 by positivity)]

theorem gauss_gauge_far {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) {F : ℂ → Alg d}
    {v : ℝ} (h : ∀ t : ℝ, gauge w (F t) ≤ gauge w (F 0) * Real.exp (v*|t|)) (t : ℝ) :
    (1+t^2) * gauge w (gaussOp F t) ≤ gaussFactor v * gauge w (F 0) := by
  rw [gaussOp,gauge_smul,gauss_real,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h t)
    (Real.exp_pos _).le) (by positivity : 0 ≤ 1+t^2)).trans
  rw [mul_left_comm (Real.exp _),← Real.exp_add,mul_comm (gauge _ _),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (gauge_nn hw _)
  apply le_trans _ (exp_quadratic t v)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

theorem gauss_gauge_near {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) {F : ℂ → Alg d}
    {P : ℝ} {t : ℝ} (ht : |t| ≤ 1)
    (h : gauge w (F t-F 0) ≤ |t| * (P*gauge w (F 0))) :
    gauge w (gaussOp F t-F 0) ≤ |t| * ((P+1)*gauge w (F 0)) := by
  let z := Complex.exp (-(t:ℂ)^2)
  have he : gaussOp F t-F 0 = z • (F t-F 0) + (z-1) • F 0 := by
    rw [smul_sub,sub_smul,one_smul,sub_add_sub_cancel,gaussOp]
  rw [he]
  apply (gauge_add hw _ _).trans
  rw [gauge_smul,gauge_smul]
  exact (add_le_add ((mul_le_of_le_one_left (gauge_nn hw _) (gauss_decay t)).trans h)
    (mul_le_mul_of_nonneg_right (gauss_change ht) (gauge_nn hw _))).trans_eq (by ring)


end TwoD.B
