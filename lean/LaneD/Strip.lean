import LaneD.Disk
noncomputable section
open Complex Metric Set Filter Topology
open scoped Real
namespace TwoD.D
set_option maxHeartbeats 550000

def toUpper (a : ℝ) (z : ℂ) := (a:ℂ) * ((1+z)/(1-z)) * I
def toStrip (a : ℝ) (z : ℂ) := log (toUpper a z) / (π:ℂ) * (-I)
def toDisk (a : ℝ) (w : ℂ) := (w - a*I)/(w + a*I)

theorem upper_pos {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : ‖z‖ < 1) :
    0 < (toUpper a z).im := by
  have hn : 1-z ≠ 0 := sub_ne_zero.mpr (by intro he; rw [← he,norm_one] at hz; exact (lt_irrefl _ hz))
  rw [toUpper,mul_I_im,re_ofReal_mul,div_re,← add_div]
  apply mul_pos ha
  apply div_pos _ (normSq_pos.mpr hn)
  have hh := pow_lt_pow_left₀ hz (norm_nonneg _) (by decide : 2 ≠ 0)
  rw [← normSq_eq_norm_sq,normSq_apply] at hh
  simp only [add_re,add_im,sub_re,sub_im,one_re,one_im]
  nlinarith

theorem strip_inside {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : ‖z‖ < 1) :
    0 < (toStrip a z).re ∧ (toStrip a z).re < 1 := by
  have hu := upper_pos ha hz
  have hp : 0 < arg (toUpper a z) := lt_of_le_of_ne (arg_nonneg_iff.mpr hu.le)
    (fun he => hu.ne' (arg_eq_zero_iff.mp he.symm).2)
  have hl : arg (toUpper a z) < π := arg_lt_pi_iff.mpr (.inr hu.ne')
  have e : (toStrip a z).re = arg (toUpper a z) / π := by
    simp [toStrip,div_eq_mul_inv,← ofReal_inv,mul_re,mul_im,log_im]
  rw [e]
  exact ⟨div_pos hp Real.pi_pos,(div_lt_one Real.pi_pos).mpr hl⟩

theorem strip_holo {a : ℝ} (ha : 0 < a) : DifferentiableOn ℂ (toStrip a) (ball 0 1) := by
  have hd : DifferentiableOn ℂ (toUpper a) (ball 0 1) := by
    have h : ∀ z ∈ ball (0:ℂ) 1, 1 - z ≠ 0 := by
      intro z hz
      refine sub_ne_zero.mpr fun he => ?_
      rw [← he,mem_ball_zero_iff,norm_one] at hz
      exact lt_irrefl _ hz
    unfold toUpper
    exact (((differentiableOn_const _).mul
      (((differentiableOn_const _).add differentiableOn_id).div
        ((differentiableOn_const _).sub differentiableOn_id) h))).mul_const _
  exact ((hd.clog fun z hz => mem_slitPlane_iff.mpr
    (.inr (upper_pos ha (mem_ball_zero_iff.mp hz)).ne')).div_const _).mul_const _

theorem strip_center (y : ℝ) :
    toStrip (Real.exp (-(π*y))) 0 = 1/2 + (y:ℂ)*I := by
  have hp : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [toStrip,toUpper,add_zero,sub_zero,div_one,mul_one,
    log_ofReal_mul (Real.exp_pos _) I_ne_zero,Real.log_exp,log_I,ofReal_neg,ofReal_mul]
  field_simp
  linear_combination (norm := ring) -I_sq

theorem disk_data {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : 0 < w.im) :
    ‖toDisk a w‖ < 1 ∧ toUpper a (toDisk a w) = w ∧
    (1-‖toDisk a w‖^2) * ‖w + a*I‖^2 = 4*a*w.im := by
  have hd : w + a*I ≠ 0 := by
    intro he
    have := congrArg Complex.im he
    simp at this
    linarith
  have hi : (a:ℂ)*I ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr ha.ne') I_ne_zero
  have hh : ‖w + a*I‖^2 - ‖w - a*I‖^2 = 4*a*w.im := by
    simp only [← normSq_eq_norm_sq,normSq_apply,add_re,add_im,sub_re,sub_im,mul_I_im,
      mul_I_re,ofReal_im,ofReal_re]
    ring
  have he : 1 - (w - a*I)/(w + a*I) = 2*(a*I)/(w + a*I) := by
    field_simp
    ring
  refine ⟨?_,?_,?_⟩
  · rw [toDisk,norm_div,div_lt_one (norm_pos_iff.mpr hd)]
    nlinarith [norm_nonneg (w + a*I),norm_nonneg (w - a*I),mul_pos ha hw]
  · rw [toUpper,toDisk,he]
    have hn := ofReal_ne_zero.mpr ha.ne'
    field_simp
    ring
  · rw [toDisk,norm_div,div_pow,sub_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hd))]
    exact hh

end TwoD.D
