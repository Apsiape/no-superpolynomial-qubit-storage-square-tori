import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import LaneA.Weight
noncomputable section
open Metric Set Filter Topology
open scoped ComplexConjugate Real
namespace TwoD.D
set_option maxHeartbeats 500000

theorem half_identity (x y : ℂ) :
    ‖x + conj y‖^2 - ‖x-y‖^2 = 4 * x.re * y.re := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im]
  ring

/-- Harnack on the disk, in the squared form needed in the boundary limit. -/
theorem disk_positive {f : ℂ → ℂ} (h : DifferentiableOn ℂ f (ball 0 1))
    (hp : ∀ z, ‖z‖ < 1 → 0 ≤ (f z).re) {z : ℂ} (hz : ‖z‖ < 1) :
    (f 0).re * (1 - ‖z‖^2) ≤ 4 * (f z).re := by
  have hz' := hp z hz
  have h0 := hp 0 (by simp)
  rcases h0.eq_or_lt with h0 | h0
  · rw [← h0,zero_mul]
    positivity
  let g := fun w => (f w - f 0) / (f w + conj (f 0))
  have hden (w : ℂ) (hw : w ∈ ball (0:ℂ) 1) : f w + conj (f 0) ≠ 0 := by
    have hv := hp w (mem_ball_zero_iff.mp hw)
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  have hd : DifferentiableOn ℂ g (ball 0 1) :=
    (h.sub_const _).div (h.add_const _) hden
  have hm : MapsTo g (ball 0 1) (closedBall 0 1) := by
    intro w hw
    rw [mem_closedBall_zero_iff]
    unfold g
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (hden w hw)),one_mul]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    exact sub_nonneg.mp ((half_identity _ _).symm ▸
      (show 0 ≤ 4 * (f w).re * (f 0).re from
        mul_nonneg (mul_nonneg (by norm_num) (hp w (mem_ball_zero_iff.mp hw))) h0.le))
  have he := Complex.norm_le_norm_of_mapsTo_ball hd hm (by simp [g]) hz
  unfold g at he
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (hden z (mem_ball_zero_iff.mpr hz)))] at he
  have hs := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [mul_pow] at hs
  have hv : (f 0).re ≤ ‖f z + conj (f 0)‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    simp [hz']
  apply (mul_le_mul_iff_left₀ h0).mp
  have hsq := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0.le hv 2)
    (show 0 ≤ 1 - ‖z‖^2 by nlinarith [norm_nonneg z])
  nlinarith [half_identity (f z) (f 0)]

end TwoD.D
