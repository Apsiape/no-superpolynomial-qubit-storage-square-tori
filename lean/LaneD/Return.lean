import LaneD.Norming
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B

theorem dual_pair {σ A ρ : Op ι} (hp : σ.PosDef) (ht : trace σ = 1) (ha : ‖A‖ ≤ 1)
    (hr : ρ.PosDef) (hn : trace ρ = 1) {B C : Op ι} {p q : ℝ}
    (hB : ‖B‖ ≤ p) (hC : ‖C‖ ≤ q) (hpq : 0 < p*q)
    {z : ℂ} (hz : z.re ∈ Icc (0:ℝ) 1) :
    ‖trace (dualPower σ A z * (B * powM ρ z * C))‖ ≤ p*q := by
  have h : OnStrip 0 1 (fun w => trace (dualPower σ A w * (B * powM ρ w * C))) :=
    slab_trace (slab_mul (dualPower_strip _ _) (slab_mul
      (slab_mul (slab_const B) (slab_pow ρ id id differentiable_id continuous_id (fun _ => rfl)))
      (slab_const C)))
  have hp' := (norm_nonneg _).trans hB
  have h0 (w : ℂ) (hw : w.re = 0) : ‖trace (dualPower σ A w * (B * powM ρ w * C))‖ ≤ p*q := by
    apply ((dualPower_test hp ht ha).left w hw _).trans
    apply (norm_mul_le _ _).trans
    exact mul_le_mul ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (unitary_bound (powM_unitary ρ hw))).trans hB))
      hC (norm_nonneg _) hp'
  have h1 (w : ℂ) (hw : w.re = 1) : ‖trace (dualPower σ A w * (B * powM ρ w * C))‖ ≤ p*q := by
    rw [← mul_assoc,trace_mul_comm _ C,← mul_assoc,← mul_assoc,trace_mul_comm _ (powM ρ w)]
    apply (powM_trace hr hn hw _).trans
    rw [mul_comm p]
    exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (dualPower_end ha σ hw)).trans hC))
      hB (norm_nonneg _) ((norm_nonneg _).trans hC))
  have hb := slab_three h zero_lt_one h0 h1 (z := z) hz
  rw [← Real.rpow_add hpq,sub_add_cancel,Real.rpow_one] at hb
  exact hb

theorem dual_error_end {σ A ρ K W : Op ι} (hp : σ.PosDef) (ht : trace σ = 1) (ha : ‖A‖ ≤ 1)
    (hr : ρ.PosDef) (hn : trace ρ = 1) (hw : ‖W‖ ≤ 1) {B : ℝ} (hb : 0 < B)
    {z : ℂ} (hz : z.re ∈ Icc (0:ℝ) 1) (he : ‖move K z W‖ ≤ B) :
    ‖trace (dualPower σ A z * powerError K ρ W z)‖ ≤ 1+B := by
  have hI : ‖(1:Op ι)‖ ≤ 1 := unitary_bound (one_mem _)
  have h1 := dual_pair hp ht ha hr hn hw hI (by norm_num) hz
  have h2 := dual_pair hp ht ha hr hn hI he (by simpa) hz
  rw [mul_one,mul_one] at h1
  rw [one_mul,one_mul] at h2
  rw [powerError,err,mul_sub,trace_sub]
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

def damp (z : ℂ) := Complex.exp ((z-1/2)^2)

theorem damp_norm (z : ℂ) :
    ‖damp z‖ = Real.exp ((z.re-1/2)^2-z.im^2) := by
  rw [damp,Complex.norm_exp]
  congr 1
  simp [pow_two,Complex.mul_re]

theorem damp_strip {l u : ℝ} (hl : 0 ≤ l) (hu : u ≤ 1) : OnStrip l u damp := by
  refine ⟨by unfold damp; fun_prop,Real.exp 1,(Real.exp_pos _).le,?_⟩
  intro z a b
  rw [damp_norm,Real.exp_le_exp]
  nlinarith [sq_nonneg z.im, mul_nonneg (hl.trans a) (sub_nonneg.mpr (b.trans hu))]

theorem damp_left {x C : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) {z : ℂ} (hz : z.re = x) :
    ‖damp z‖ * Real.exp (C * |z.im|) ≤ Real.exp (1+C^2) := by
  rw [damp_norm,← Real.exp_add,Real.exp_le_exp,hz]
  nlinarith [sq_nonneg (C-|z.im|),sq_abs z.im,mul_nonneg hx (sub_nonneg.mpr hx')]

def share (l u : ℝ) := (1/2-l)/(u-l)

theorem damped_interpolation {l u : ℝ} (hl : 0 < l) (hl' : l < 1/2)
    (hu : 1/2 < u) (hu' : u ≤ 1)
    {f : ℂ → ℂ} (hf : OnStrip l u f) {B C D : ℝ}
    (hB : 0 ≤ B)
    (left : ∀ v : ℝ, ‖f (vertical l v)‖ ≤ B * Real.exp (C*|v|))
    (right : ∀ z : ℂ, z.re = u → ‖f z‖ ≤ D) :
    ‖f (1/2)‖ ≤ (B * Real.exp (1+C^2)) ^ (1-share l u) *
      (Real.exp 1 * D) ^ share l u := by
  have hL (z : ℂ) (hz : z.re = l) :
      ‖damp z * f z‖ ≤ B * Real.exp (1+C^2) := by
    have h := left z.im
    rw [← hz,vertical_id] at h
    rw [norm_mul]
    apply (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (damp_left hl.le (by linarith) hz) hB
  have hR (z : ℂ) (hz : z.re = u) :
      ‖damp z * f z‖ ≤ Real.exp 1 * D := by
    rw [norm_mul]
    apply mul_le_mul _ (right z hz) (norm_nonneg _) (Real.exp_pos _).le
    rw [damp_norm,Real.exp_le_exp,hz]
    nlinarith [sq_nonneg z.im,mul_nonneg (hl.le.trans (hl'.le.trans hu.le)) (sub_nonneg.mpr hu')]
  have h := slab_three (slab_mul (damp_strip hl.le hu') hf) (hl'.trans hu)
    hL hR (z := 1/2) (by simp; constructor <;> linarith)
  have hd : damp (1/2) = 1 := by simp [damp]
  simpa only [hd,one_mul,show ((1/2:ℂ)).re = 1/2 by simp,share] using h

/-- Return from the short line to the square root. The cost of the
opposite edge involves only the completed, conjugated operator. -/
theorem half_interpolate [Nonempty ι] {K ρ W : Op ι} (hk : K.IsHermitian)
    (hp : ρ.PosDef) (ht : trace ρ = 1) (hw : ‖W‖ ≤ 1)
    {s u M C B : ℝ} (hs : 0 < s) (hs' : s < 1/2) (hu : 1/2 < u) (hu' : u ≤ 1)
    (hm : 0 ≤ M) (hb : 0 < B)
    (hl : ∀ v : ℝ, Tested (vertical s v) (powerError K ρ W (vertical s v))
      (M * Real.exp (C*|v|)))
    (hr : ‖move K u W‖ ≤ B) :
    TwoD.hs (powerError K ρ W (1/2)) ≤
      2 * ((M * Real.exp (1+C^2)) ^ (1-share s u) *
        (Real.exp 1 * (1+B)) ^ share s u) := by
  obtain ⟨σ,A,hσ,hσt,hA,hN⟩ := norming (powerError K ρ W (1/2))
  apply hN.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact damped_interpolation hs hs' hu hu'
    (slab_trace (slab_mul (dualPower_strip σ A) (slab_error hk ρ W))) hm
    (fun v => hl v _ (dualPower_test hσ hσt hA)) (fun z hz =>
      dual_error_end hσ hσt hA hp ht hw hb
        ⟨by rw [hz];linarith,by rwa [hz]⟩ (by rwa [move_norm hk,hz]))

end TwoD.D
