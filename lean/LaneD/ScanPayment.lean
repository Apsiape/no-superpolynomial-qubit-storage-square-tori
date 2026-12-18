import LaneD.ShiftCost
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

theorem wave_scan [Nonempty ι] {H : Op ι} (hh : H.IsHermitian) (A : Op ι)
    (R : Op ι →L[ℂ] ℂ) (t u a w : ℝ) (ha : 0 < a) :
    scan a (fun v => D.wave R H A (t+v)) u w = R (spread H A a (t+u) w) := by
  have h := spread_int hh ha A (t+u) w
  rw [scan,spread,← R.integral_comp_comm h]
  simp only [D.wave,map_smul,smul_eq_mul,add_assoc]

theorem scan_read [Nonempty ι] {H : Op ι} (hh : H.IsHermitian) (A : Op ι)
    (P : Op ι →L[ℂ] ℂ) {c : Convention} {β R M : ℝ} (hc : BareCalibration c β R)
    (hm : 0 < M) {l : ℝ} (hl : l ∈ window) (t u : ℝ) :
    M * ‖scan (precision c) (normalize (D.wave P H A) t M) u (bareCenter β l c)‖ ≤
      R * ‖P (turn H (t+u-offset l c) (jump c β l H A))‖ := by
  rw [jump_spread hh,sub_add_cancel,map_smul,smul_eq_mul,← wave_scan hh A P t u _ _ (precision_pos c),
    ← normalize_scan _ _ _ _ _ hm,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hm,← mul_assoc R]
  exact le_mul_of_one_le_left (by positivity) (hc l hl).2.1

def jumpCap (b : Bounds) (c : Convention) (R : ℝ) := 2*(R*(radius (precision c)*width b))

theorem jump_cap {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    (F : Tests d) (x : S) (a : Labels d x) {c : Convention} {R : ℝ}
    (hr : 0 < R) (hc : BareCalibration c β R) {l : ℝ} (hl : l ∈ window) (t : ℝ) :
    2*‖B.liftR κ (turn (energy h) t (jump c β l (energy h) (letter F x a)))‖ ≤ jumpCap b c R := by
  let _ := config_ne d
  have hk := energy_hermitian h
  refine mul_le_mul_of_nonneg_left ((B.lift_norm _).trans ?_) (by norm_num)
  rw [jump_spread hk,norm_smul]
  exact mul_le_mul (hc l hl).1 ((spread_norm hk _ _ _ _).trans
    (mul_le_mul_of_nonneg_left (letter_norm hh F x a) (radius_pos (precision_pos c)).le))
    (norm_nonneg _) hr.le

theorem error_tail {a : ℝ} (ha : 1 ≤ a) {K : Op ι} (hk : K.IsHermitian) (ρ X : Op ι) :
    Integrable (fun y => exp (-a*|y|)*hs (powerError K ρ X (midZ y))^2) := by
  have h := slab_error (l := 0) (u := 1) hk ρ X
  obtain ⟨C,hc,hC⟩ := h.2
  have hd := h.1.continuous.comp midZ_cont
  simp only [← vecHS_norm]
  have he : Continuous (fun y : ℝ => exp (-a*|y|)) := by fun_prop
  apply (tail_mass.1.mul_const ((‖vecHS (ι := ι)‖ * C)^2)).mono'
    (he.mul (((vecHS.continuous.comp hd).norm).pow 2)).aestronglyMeasurable
  refine Eventually.of_forall fun y => ?_
  simp only [Pi.mul_apply,Pi.pow_apply,Function.comp_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _))]
  apply mul_le_mul _ _ (sq_nonneg _) (exp_pos _).le
  · exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right ha (abs_nonneg y)])
  · exact pow_le_pow_left₀ (norm_nonneg _) ((vecHS.le_opNorm (powerError K ρ X (midZ y))).trans
      (mul_le_mul_of_nonneg_left (hC (midZ y) (by rw [midZ_re];norm_num)
        (by rw [midZ_re];norm_num)) (norm_nonneg _))) 2

theorem density_tail {β : ℝ} (hb : 0 < β) {H : Op ι} (hh : H.IsHermitian)
    (J : Op ι) (ρ : Op (ι × κ)) (r : ℝ) : Integrable (fun y => density β H J ρ y r) := by
  let X := B.liftR κ (turn H r J)
  have hk := B.lift_herm (κ := κ) (scaled_herm hh β)
  have hi := error_tail (a := π+1) (by linarith [pi_pos]) hk ρ X
  have hc := (kernel_cont hb).comp (show Continuous (fun y : ℝ => r+β*y/2) by fun_prop)
  have he : (fun y => density β H J ρ y r) = fun y => kernel β (r+β*y/2) *
      (exp (-(π+1)*|y|) * hs (powerError (B.liftR κ (β • H)) ρ X (midZ y))^2) := by
    funext y;rw [density,mul_left_comm]
  rw [he]
  apply (hi.const_mul β⁻¹).mono' (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  refine Eventually.of_forall fun y => ?_
  simp only [Function.comp_apply,Pi.mul_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (kernel_pos hb _).le (mul_nonneg (exp_pos _).le
    (sq_nonneg _)))]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (exp_pos _).le (sq_nonneg _))
  rw [kernel,inv_le_inv₀ (mul_pos hb (cosh_pos _)) hb]
  exact le_mul_of_one_le_right hb.le (one_le_cosh _)

theorem density_compare {β p : ℝ} (hb : 0 < β) (hp : 1 ≤ p) (t : ℝ)
    {z u : ℝ} (hz : |z| ≤ 1) (hu : |u| ≤ 1) {H : Op ι} (hh : H.IsHermitian)
    (J : Op ι) (ρ : Op (ι × κ))
    :
    (∫ y, exp (-decay*|y|)*hs (powerError (B.liftR κ (β • H)) ρ
      (B.liftR κ (turn H (t+u-z) J)) (midZ y))^2) ≤
    exp (rateExp β * |t|)^p * (timeCost β * ∫ y, density β H J ρ y (t+u-z)) := by
  have hi := density_tail hb hh J ρ (t+u-z)
  rw [← integral_const_mul,← integral_const_mul]
  apply integral_mono (error_int (B.lift_herm (scaled_herm hh β)) ρ _) ((hi.const_mul _).const_mul _)
  intro y
  simp only [density,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by simpa only [← mul_assoc] using shift_pay hb hp t y hz hu)
    (sq_nonneg _)

end TwoD.D
