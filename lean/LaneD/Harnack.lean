import LaneD.Strip
noncomputable section
open Complex Metric Set Filter Topology
open scoped Real
namespace TwoD.D
set_option maxHeartbeats 700000

theorem strip_compare {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f {z | 0 < z.re ∧ z.re < 1})
    (hp : ∀ z : ℂ, 0 < z.re → z.re < 1 → (f z).re ≤ 1)
    (y : ℝ) {x : ℝ} (hx : 0 < x) (hx' : x < 1) :
    let a := Real.exp (-(π*y))
    (1-(f (1/2 + (y:ℂ)*I)).re) * a * Real.sin (π*x) ≤
      (1-(f x).re) * (1 + a^2 + 2*a*Real.sin (π*x)) := by
  intro a
  have ha : 0 < a := Real.exp_pos _
  let F := fun z => 1 - f (toStrip a z)
  have hd : DifferentiableOn ℂ F (ball 0 1) :=
    differentiableOn_const _ |>.sub (hf.comp (strip_holo ha)
      fun z hz => strip_inside ha (mem_ball_zero_iff.mp hz))
  have hh (z : ℂ) (hz : ‖z‖ < 1) : 0 ≤ (F z).re := by
    have h := strip_inside ha hz
    rw [show F z = 1 - f (toStrip a z) from rfl,sub_re,one_re]
    exact sub_nonneg.mpr (hp _ h.1 h.2)
  let w := exp (((π*x:ℝ):ℂ)*I)
  have h1 : w.im = Real.sin (π*x) := by simp [w,exp_im]
  have h2 : 0 < π*x := mul_pos Real.pi_pos hx
  have h3 : π*x < π := mul_lt_of_lt_one_right Real.pi_pos hx'
  have hw : 0 < w.im := h1.symm ▸ Real.sin_pos_of_pos_of_lt_pi h2 h3
  obtain ⟨hz,he,hr⟩ := disk_data ha hw
  have he' : toStrip a (toDisk a w) = (x:ℂ) := by
    have hpi : (π:ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    have hw' : log w = ((π*x:ℝ):ℂ)*I := by
      unfold w
      rw [log_exp] <;> simp only [mul_I_im,ofReal_re] <;> linarith [Real.pi_pos]
    rw [toStrip,he,hw',ofReal_mul,mul_assoc,mul_div_cancel_left₀ _ hpi,mul_assoc,
      mul_neg,I_mul_I,neg_neg,mul_one]
  have h4 : ‖w + a*I‖^2 = 1 + a^2 + 2*a*Real.sin (π*x) := by
    have hn : ‖w‖ = 1 := norm_exp_ofReal_mul_I _
    have hs : ‖w + a*I‖^2 = ‖w‖^2 + a^2 + 2*a*w.im := by
      simp only [← normSq_eq_norm_sq,normSq_apply,add_re,add_im,mul_I_re,mul_I_im,
        ofReal_re,ofReal_im]
      ring
    rw [hs,hn,h1,one_pow]
  have hs := disk_positive hd hh hz
  simp only [F,he',sub_re,one_re,show toStrip a 0 = _ from strip_center y] at hs
  have hb := mul_le_mul_of_nonneg_right hs (sq_nonneg ‖w + a*I‖)
  rw [mul_assoc,hr,h1,h4] at hb
  linarith

theorem right_order {l r : ℝ → ℝ} {u v : ℝ} (hl : HasDerivAt l u 0)
    (hr : HasDerivAt r v 0) (h0 : l 0 = r 0) (h : ∀ x : ℝ, 0 < x → x < 1 → l x ≤ r x) :
    u ≤ v := by
  apply le_of_tendsto_of_tendsto hl.tendsto_slope_zero_right hr.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx hx'
  simp only [zero_add,smul_eq_mul,h0]
  exact mul_le_mul_of_nonneg_left (sub_le_sub (h x hx hx') le_rfl) (inv_nonneg.mpr (le_of_lt hx))

/-- The sharp coefficient in the boundary estimate of §16. -/
theorem harnack {f : ℂ → ℂ} {d : ℂ}
    (hf : DifferentiableOn ℂ f {z | 0 < z.re ∧ z.re < 1})
    (hp : ∀ z : ℂ, 0 < z.re → z.re < 1 → (f z).re ≤ 1)
    (h0 : f 0 = 1) (hd : HasDerivAt f d 0) (y : ℝ) :
    1 - (f (1/2 + (y:ℂ)*I)).re ≤ 2 * Real.cosh (π*y) / π * (-d.re) := by
  let a := Real.exp (-(π*y))
  have ha : 0 < a := Real.exp_pos _
  have hsin : HasDerivAt (fun x => Real.sin (π*x)) π 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).const_mul π).sin
  have he : HasDerivAt (fun x : ℝ => 1 - (f x).re) (-d.re) 0 :=
    (HasDerivAt.real_of_complex (z := 0) (by simpa using hd : HasDerivAt f d ((0:ℝ):ℂ))).const_sub 1
  let r := 1 - (f (1/2 + (y:ℂ)*I)).re
  have h := right_order (hsin.const_mul (r*a))
    (he.mul ((hsin.const_mul (2*a)).const_add (1+a^2)))
    (by simp [h0]) (fun _ hx hx' => strip_compare hf hp y hx hx')
  simp only [mul_zero,Real.sin_zero,add_zero,ofReal_zero,h0,one_re,sub_self,zero_mul] at h
  apply (mul_le_mul_iff_left₀ (mul_pos ha Real.pi_pos)).mp
  have hc : 2 * Real.cosh (π*y) * a = 1 + a^2 := by
    unfold a
    rw [Real.cosh_eq,Real.exp_neg]
    have hpos := Real.exp_pos (π*y)
    field_simp
  calc
    _ = r*a*π := by unfold r; ring
    _ ≤ _ := h
    _ = _ := by rw [← hc]; field_simp

end TwoD.D
