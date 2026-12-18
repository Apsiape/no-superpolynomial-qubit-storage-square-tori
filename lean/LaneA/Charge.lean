import LaneA.Scan
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 140000


open Real

def power (b : Bounds) : ℝ := 2 / alpha b

theorem power_gt (b : Bounds) : 1 < power b := by
  rw [power,lt_div_iff₀ (alpha_pos b)]
  linarith [alpha_lt b]

theorem power_pos (b : Bounds) : 0 < power b := one_pos.trans (power_gt b)

theorem power_mul (b : Bounds) : alpha b * power b = 2 := by
  rw [power,mul_div_cancel₀ _ (alpha_pos _).ne']

def timeCost (β : ℝ) := β * exp (rateExp β * 2)

theorem timeCost_pos {β : ℝ} (hb : 0 < β) : 0 < timeCost β := mul_pos hb (exp_pos _)

theorem kernel_pay {β : ℝ} (hb : 0 < β) (b : Bounds) (t : ℝ)
    {z u : ℝ} (hz : |z| ≤ 1) (hu : |u| ≤ 1) :
    1 ≤ timeCost β * kernel β (t+u-z) * (exp (rateExp β * |t|)) ^ power b := by
  let r := rateExp β
  have hr : 0 < r := rateExp_pos hb
  have ht : |t+u-z| ≤ |t|+2 := by
    linarith [abs_sub (t+u) z,abs_add_le t u]
  have h0 : |r*(t+u-z)| ≤ r*(|t|+2) := by
    rw [abs_mul,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left ht hr.le
  have hw : cosh (r*(t+u-z)) ≤ exp (r*2)*exp (r*|t|) := by
    rw [cosh_eq,← Real.exp_add,show r*2+r*|t|=r*(|t|+2) by ring]
    have he := Real.exp_le_exp.mpr ((le_abs_self _).trans h0)
    have he' := Real.exp_le_exp.mpr ((neg_le_abs _).trans h0)
    linarith
  have hp := power_gt b
  have hj := Real.one_le_exp_iff.mpr (mul_nonneg hr.le (abs_nonneg t))
  have he := Real.self_le_rpow_of_one_le hj hp.le
  have hy : β * cosh (r*(t+u-z)) ≤ timeCost β * (exp (r*|t|)) ^ power b := by
    rw [timeCost,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw.trans
      (mul_le_mul_of_nonneg_left he (exp_pos _).le)) hb.le
  rw [kernel,show 2 * π * (t + u - z) / β = r * (t+u-z) by unfold r rateExp;ring,
    mul_right_comm,← div_eq_mul_inv,one_le_div (mul_pos hb (cosh_pos _))]
  exact hy

theorem power_charge (b : Bounds) {β : ℝ} (hb : 0 < β) (t : ℝ)
    {z u : ℝ} (hz : |z| ≤ 1) (hu : |u| ≤ 1)
    {B Q x y : ℝ} (hB : 0 ≤ B) (hq : 0 ≤ Q) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : sizeAt β B t * x ≤ Q * y ^ alpha b) :
    B^power b * x^power b ≤ (timeCost β * Q^power b) * (kernel β (t+u-z) * y^2) := by
  have he := Real.rpow_le_rpow (mul_nonneg (mul_nonneg hB (exp_pos _).le) hx) h
    (power_pos b).le
  rw [mul_right_comm,Real.mul_rpow (mul_nonneg hB hx) (exp_pos _).le,
    Real.mul_rpow hB hx,Real.mul_rpow hq (Real.rpow_nonneg hy _),← Real.rpow_mul hy,
    power_mul,Real.rpow_two] at he
  have hv := kernel_pay hb b t hz hu
  apply (le_mul_of_one_le_right (mul_nonneg (Real.rpow_nonneg hB _) (Real.rpow_nonneg hx _)) hv).trans
  have he' := mul_le_mul_of_nonneg_left he (mul_nonneg (timeCost_pos hb).le
    (kernel_pos hb (t+u-z)).le)
  convert he' using 1 <;> ring


theorem bound_avg {μ : Measure ℝ} (_hs : μ window ≠ ⊤) {g : ℝ → ℝ} (hg : Integrable g μ)
    (hn : ∀ z, 0 ≤ g z) {Q : ℝ} (hq : 0 ≤ Q)
    {f : ℝ → ℝ} (hf : IntegrableOn f window μ) (h : ∀ z ∈ window, f z ≤ Q * g z) :
    (∫ z in window, f z ∂μ) ≤ Q * ∫ z, g z ∂μ := by
  apply (integral_mono_ae hf ((hg.const_mul Q).integrableOn) ?_).trans
  · rw [← integral_const_mul]
    exact setIntegral_le_integral (hg.const_mul Q)
      (Eventually.of_forall (fun z => mul_nonneg hq (hn z)))
  filter_upwards [ae_restrict_mem (show MeasurableSet window from measurableSet_Icc)] with z hz
  exact h z hz

theorem bound_shift {g : ℝ → ℝ} (hg : Integrable g) (hn : ∀ z, 0 ≤ g z) (t z : ℝ)
    {P Q : ℝ} (hq : 0 ≤ Q) {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ u ∈ window, P * f u ≤ Q * g (t+u-z)) :
    P * (∫ u in window, f u) ≤ Q * ∫ u, g u := by
  rw [← integral_const_mul,← integral_add_left_eq_self g (t-z)]
  apply bound_avg isCompact_Icc.measure_lt_top.ne (hg.comp_add_left (t-z))
    (fun u => hn _) hq (continuous_const.mul hf).continuousOn.integrableOn_Icc
  intro u hu
  rw [show t-z+u = t+u-z by ring]
  exact h u hu

theorem obs_mass (c : Convention) :
    obsMeasure c window ≠ ⊤ ∧ 1 ≤ (obsMeasure c window).toReal := by
  cases c with
  | linewidth =>
    simp [obsMeasure,window,Measure.restrict_apply,measurableSet_Icc,Real.volume_Icc,
      ENNReal.toReal_mul]
    norm_num
  | frequency =>
    simp [obsMeasure,window,Real.volume_Icc]

end TwoD.A
