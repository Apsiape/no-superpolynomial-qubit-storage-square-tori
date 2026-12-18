import LaneD.Density
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

open Real

def decay := 2*π+1

theorem decay_ge : 1 ≤ decay := by unfold decay; linarith [pi_pos]
theorem decay_pos : 0 < decay := one_pos.trans_le decay_ge

theorem shift_pay {β p : ℝ} (hb : 0 < β) (hp : 1 ≤ p) (t y : ℝ)
    {z u : ℝ} (hz : |z| ≤ 1) (hu : |u| ≤ 1) :
    exp (-decay*|y|) ≤ (exp (rateExp β * |t|)) ^ p *
      (timeCost β * (exp (-(π+1)*|y|) * kernel β (t+u-z+β*y/2))) := by
  let r := rateExp β
  let q := t+u-z+β*y/2
  have hr : 0 < r := rateExp_pos hb
  have ht : |t+u-z| ≤ |t|+2 := by linarith [abs_sub (t+u) z,abs_add_le t u]
  have h0 : |r*q| ≤ r*(|t|+2)+π*|y| := by
    rw [show r*q = r*(t+u-z) + π*y by unfold q r rateExp; field_simp]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos hr,abs_of_pos pi_pos]
    exact add_le_add (mul_le_mul_of_nonneg_left ht hr.le) le_rfl
  have hw : cosh (r*q) ≤ exp (r*(|t|+2)+π*|y|) := by
    rw [cosh_eq]
    linarith [Real.exp_le_exp.mpr ((le_abs_self _).trans h0),
      Real.exp_le_exp.mpr ((neg_le_abs _).trans h0)]
  have he := Real.self_le_rpow_of_one_le
    (Real.one_le_exp_iff.mpr (mul_nonneg hr.le (abs_nonneg t))) hp
  change _ ≤ (exp (r*|t|))^p * (timeCost β * (exp _ * kernel β q))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he
    (mul_nonneg (timeCost_pos hb).le (mul_nonneg (exp_pos _).le (kernel_pos hb q).le)))
  rw [kernel,show 2*π*q/β = r*q by unfold r rateExp;ring,← mul_assoc,← mul_assoc,
    ← div_eq_mul_inv,le_div_iff₀ (mul_pos hb (cosh_pos _))]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw hb.le) (exp_pos _).le).trans
  rw [timeCost,mul_left_comm _ β,mul_left_comm (exp _) β,mul_assoc β]
  apply le_of_eq
  unfold r decay
  simp only [← Real.exp_add]
  ring_nf

theorem vertical_mid (y : ℝ) : vertical (1/2) y = midZ y := by simp [vertical,midZ]

theorem error_int {K : Op ι} (hk : K.IsHermitian) (ρ X : Op ι) :
    Integrable (fun y => exp (-decay*|y|)*hs (powerError K ρ X (midZ y))^2) := by
  have h := slab_error (l := 0) (u := 1) hk ρ X
  obtain ⟨C,hc,hC⟩ := h.2
  have hd := h.1.continuous.comp midZ_cont
  simp only [← vecHS_norm]
  have he : Continuous (fun y : ℝ => exp (-decay*|y|)) := by fun_prop
  apply (tail_mass.1.mul_const ((‖vecHS (ι := ι)‖ * C)^2)).mono'
    (he.mul (((vecHS.continuous.comp hd).norm).pow 2)).aestronglyMeasurable
  refine Eventually.of_forall fun y => ?_
  simp only [Pi.mul_apply,Pi.pow_apply,Function.comp_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _))]
  apply mul_le_mul _ _ (sq_nonneg _) (exp_pos _).le
  · exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right decay_ge (abs_nonneg y)])
  · exact pow_le_pow_left₀ (norm_nonneg _) ((vecHS.le_opNorm (powerError K ρ X (midZ y))).trans
      (mul_le_mul_of_nonneg_left (hC (midZ y) (by rw [midZ_re];norm_num)
        (by rw [midZ_re];norm_num)) (norm_nonneg _))) 2

end TwoD.D
