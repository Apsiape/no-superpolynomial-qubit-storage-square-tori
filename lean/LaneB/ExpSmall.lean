import LaneB.RecoveryInputs
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J

def ExpSmall (f : ℕ → ℝ) := ∃ q : ℝ, 0 < q ∧
    ∀ᶠ k : ℕ in atTop, |f k| ≤ Real.exp (-q*k)

variable {f g : ℕ → ℝ} {q : ℝ}

theorem exp_vanish (hq : 0 < q) :
    Tendsto (fun k : ℕ => Real.exp (-q*k)) atTop (𝓝 0) := by
  simpa only [Function.comp_def,neg_mul] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hq)

theorem small_expRate (hq : 0 < q) : ExpSmall (fun k : ℕ => Real.exp (-q*k)) :=
  ⟨q,hq,Eventually.of_forall (fun _ => (abs_of_pos (Real.exp_pos _)).le)⟩

theorem ExpSmall.vanish (h : ExpSmall f) : Tendsto f atTop (𝓝 0) := by
  obtain ⟨q,hq,h⟩ := h
  exact squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using h) (exp_vanish hq)

theorem ExpSmall.mono (h : ExpSmall f) (he : ∀ᶠ k in atTop, |g k| ≤ |f k|) :
    ExpSmall g := by
  obtain ⟨q,hq,h⟩ := h
  exact ⟨q,hq,he.and h |>.mono fun _ h => h.1.trans h.2⟩

theorem ExpSmall.scale (h : ExpSmall f) (c : ℝ) : ExpSmall (fun k => c*f k) := by
  obtain ⟨q,hq,h⟩ := h
  have ht := (exp_vanish (half_pos hq)).const_mul |c|
  rw [mul_zero] at ht
  refine ⟨q/2,half_pos hq,?_⟩
  filter_upwards [h,ht.eventually (gt_mem_nhds zero_lt_one)] with k hk hu
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left hk (abs_nonneg c)).trans
  rw [show -q*(k:ℝ) = -(q/2)*k + -(q/2)*k by ring,Real.exp_add,← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le hu.le

theorem ExpSmall.times (h : ExpSmall f) (c : ℝ) : ExpSmall (fun k => f k*c) :=
  by simpa only [mul_comm c] using h.scale c

theorem ExpSmall.add (h : ExpSmall f) (j : ExpSmall g) : ExpSmall (fun k => f k+g k) := by
  obtain ⟨q,hq,h⟩ := h
  obtain ⟨p,hp,j⟩ := j
  apply ((small_expRate (lt_min hq hp)).scale 2).mono
  filter_upwards [h,j] with k hk hj
  apply (abs_add_le _ _).trans
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*Real.exp _),two_mul]
  exact add_le_add (hk.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg _))))
    (hj.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg _))))

theorem ExpSmall.mul (h : ExpSmall f) (j : ExpSmall g) : ExpSmall (fun k => f k*g k) := by
  apply h.mono
  have he := j.vanish.abs
  rw [abs_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one)] with k hk
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hk.le

theorem ExpSmall.root (h : ExpSmall f) : ExpSmall (fun k => Real.sqrt (f k)) := by
  obtain ⟨q,hq,h⟩ := h
  refine ⟨q/2,half_pos hq,?_⟩
  filter_upwards [h] with k hk
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,?_⟩)
  rw [pow_two,← Real.exp_add,show -(q/2)*(k:ℝ) + -(q/2)*k = -q*k by ring]
  exact (le_abs_self _).trans hk

theorem ExpSmall.linear (h : ExpSmall f) : ExpSmall (fun k => (k:ℝ)*f k) := by
  obtain ⟨q,hq,h⟩ := h
  have ht := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hq))
  simp only [Function.comp_def,pow_one,← neg_mul,mul_assoc] at ht
  refine ⟨q/2,half_pos hq,?_⟩
  filter_upwards [h,ht.eventually (gt_mem_nhds (half_pos hq))] with k hk hu
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  apply (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _)).trans
  rw [show -q*(k:ℝ) = -(q/2)*k + -(q/2)*k by ring,Real.exp_add,← mul_assoc]
  apply mul_le_of_le_one_left (Real.exp_pos _).le
  exact (mul_lt_mul_iff_right₀ (half_pos hq)).mp (by rw [mul_one]; exact hu) |>.le

theorem ExpSmall.times_linear (h : ExpSmall f) : ExpSmall (fun k => f k*(k:ℝ)) := by
  simpa only [mul_comm _ (f _)] using h.linear

theorem ExpSmall.below (h : ExpSmall f) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ k in atTop, f k < b := h.vanish.eventually (gt_mem_nhds hb)

theorem ExpSmall.bound (h : ExpSmall f) :
    ∃ q : ℝ, 0 < q ∧ ∀ᶠ k : ℕ in atTop, f k ≤ Real.exp (-q*k) := by
  obtain ⟨q,hq,h⟩ := h
  exact ⟨q,hq,h.mono fun _ hk => (le_abs_self _).trans hk⟩

end TwoD.B

