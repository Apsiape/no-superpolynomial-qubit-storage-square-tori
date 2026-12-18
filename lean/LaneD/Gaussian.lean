import LaneD.Primitive
import LaneA.Charge
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

open TwoD.A

def modSq (f : ℂ → ℂ) (v d : ℝ) (z : ℂ) :=
  Complex.exp (2 * ((z-v*Complex.I)^2 - d*z)) * (f z)^2

theorem modSq_norm (f : ℂ → ℂ) (v d : ℝ) (z : ℂ) :
    ‖modSq f v d z‖ =
      Real.exp (2 * (z.re^2 - (z.im-v)^2 - d*z.re)) * ‖f z‖^2 := by
  rw [modSq,norm_mul,Complex.norm_exp,norm_pow]
  congr 2
  simp [pow_two,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]

theorem modSq_cont (f : ℂ → ℂ) (hf : Continuous f) (v d : ℝ) : Continuous (modSq f v d) := by
  unfold modSq
  fun_prop

theorem modSq_dom {f : ℂ → ℂ} (hf : OnStrip 0 (1/2) f) (v d : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1/2 →
      ‖modSq f v d z‖ ≤ C * Real.exp (-2*(z.im-v)^2) := by
  obtain ⟨B,hb,hB⟩ := hf.2
  refine ⟨Real.exp (2*(1+|d|))*B^2,by positivity,fun z h h' => ?_⟩
  have hd : -d*z.re ≤ |d| := (mul_le_mul_of_nonneg_right (neg_le_abs d) h).trans
    (mul_le_of_le_one_right (abs_nonneg _) (by linarith))
  rw [modSq_norm,mul_right_comm,← Real.exp_add]
  exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith))
    (pow_le_pow_left₀ (norm_nonneg _) (hB z h h') 2) (sq_nonneg _) (Real.exp_pos _).le

theorem modSq_strip {f : ℂ → ℂ} (hf : OnStrip 0 (1/2) f) (v d : ℝ) :
    OnStrip 0 (1/2) (modSq f v d) := by
  obtain ⟨C,hc,hC⟩ := modSq_dom hf v d
  refine ⟨?_,C,hc,fun z a b => (hC z a b).trans (mul_le_of_le_one_right hc
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (z.im-v)])))⟩
  have h := hf.1
  unfold modSq
  fun_prop

theorem modSq_int {f : ℂ → ℂ} (hf : OnStrip 0 (1/2) f) (v d : ℝ)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1/2) :
    Integrable (fun y => ‖modSq f v d (vertical s y)‖) := by
  obtain ⟨C,_,hC⟩ := modSq_dom hf v d
  have hi := ((integrable_exp_neg_mul_sq (show (0:ℝ) < 2 by norm_num)).comp_sub_right v).const_mul C
  apply hi.mono' (((modSq_cont f hf.1.continuous v d).comp (vertical_cont s)).norm.aestronglyMeasurable)
  refine Eventually.of_forall fun y => ?_
  simpa only [Function.comp_apply,norm_norm,vertical_im] using
    hC (vertical s y) (by rwa [vertical_re]) (by rwa [vertical_re])

theorem modSq_left {f : ℂ → ℂ} (hf : OnStrip 0 (1/2) f) (v d : ℝ)
    {L : ℝ} (hl : ∀ z : ℂ, z.re = 0 → ‖f z‖ ≤ L) :
    sideL1 (modSq f v d) 0 (radius 2 * L^2) := by
  have hi := modSq_int hf v d le_rfl (by norm_num)
  have hg := ((integrable_exp_neg_mul_sq (show (0:ℝ) < 2 by norm_num)).comp_sub_right v).mul_const (L^2)
  refine ⟨hi,(integral_mono hi hg ?_).trans_eq ?_⟩
  · intro y
    dsimp only
    rw [modSq_norm,vertical_re,vertical_im,
      show 2*((0:ℝ)^2 - (y-v)^2 - d*0) = -2*(y-v)^2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (hl _ (vertical_re _ _)) _) (Real.exp_pos _).le
  · rw [integral_mul_const,integral_sub_right_eq_self (fun t => Real.exp (-2*t^2)),radius_int]

theorem gaussian_pay {b : ℝ} (hb : 0 ≤ b) (v y : ℝ) :
    2 * ((1/2:ℝ)^2 - (y-v)^2) + b * |y| ≤ 1 + b^2 + b*|v| := by
  have ht : |y| ≤ |y-v| + |v| := by simpa using abs_add_le (y-v) v
  nlinarith [mul_le_mul_of_nonneg_left ht hb,sq_nonneg (b-|y-v|),sq_abs (y-v),
    sq_nonneg (y-v)]

theorem modSq_right {f : ℂ → ℂ} (hf : OnStrip 0 (1/2) f) (v : ℝ)
    {b E : ℝ} (hb : 0 ≤ b) (he : 0 < E) {R : ℝ → ℝ}
    (hr : ∀ y, ‖f (vertical (1/2) y)‖^2 ≤ R y)
    (hi : Integrable (fun y => Real.exp (-b*|y|)*R y))
    (hE : (∫ y, Real.exp (-b*|y|)*R y) ≤ E) :
    sideL1 (modSq f v (Real.log E+b*|v|)) (1/2) (Real.exp (1+b^2)) := by
  let C := Real.exp (1+b^2) / E
  have hc : 0 < C := by unfold C; positivity
  have hj := modSq_int hf v (Real.log E+b*|v|) (by norm_num) (le_refl (1/2))
  refine ⟨hj,(integral_mono hj (hi.const_mul C) ?_).trans ?_⟩
  · intro y
    dsimp only
    rw [modSq_norm,vertical_re,vertical_im,← mul_assoc]
    apply mul_le_mul _ (hr y) (sq_nonneg _) (by positivity)
    unfold C
    rw [← Real.exp_log he,Real.log_exp,← Real.exp_sub,← Real.exp_add,Real.exp_le_exp]
    linarith [gaussian_pay hb v y]
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hE hc.le).trans_eq (div_mul_cancel₀ _ he.ne')

end TwoD.D
