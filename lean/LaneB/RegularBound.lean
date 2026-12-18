import LaneB.GaussRatio
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem ratio_far {z : ℂ} (hz : z.im ∈ low) (hr : 1 ≤ |z.re|) :
    (1+z.re^2) * ‖z⁻¹ - (z+Complex.I)⁻¹‖ ≤ 2 := by
  have h1 := hr.trans (Complex.abs_re_le_norm z)
  have hn := norm_pos_iff.mp (zero_lt_one.trans_le h1)
  have h2 : |z.re| ≤ ‖z+Complex.I‖ := by simpa using Complex.abs_re_le_norm (z+Complex.I)
  have hp := plus_i_ne hz
  rw [show z⁻¹ - (z+Complex.I)⁻¹ = Complex.I / (z*(z+Complex.I)) by field_simp; ring,
    norm_div,Complex.norm_I,norm_mul,← mul_div_assoc,mul_one]
  apply (div_le_iff₀ (by positivity : 0 < ‖z‖*‖z+Complex.I‖)).mpr
  have h3 := mul_le_mul (Complex.abs_re_le_norm z) h2 (abs_nonneg _) (norm_nonneg _)
  nlinarith [sq_abs z.re]

theorem regular_far {F : ℂ → Op ι} {C : ℝ} (h : ∀ z : ℂ, z.im ∈ low →
    (1+z.re^2) * ‖gaussOp F z‖ ≤ C)
    {z : ℂ} (hz : z.im ∈ low) (hr : 1 ≤ |z.re|) :
    (1+z.re^2) * ‖regular F z‖ ≤ C + 2 * ‖F 0‖ := by
  have h1 := hr.trans (Complex.abs_re_le_norm z)
  have hn := norm_pos_iff.mp (zero_lt_one.trans_le h1)
  rw [regular_eq F hn]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ 1+z.re^2)).trans
  rw [mul_add,norm_smul,norm_smul,norm_div,← mul_assoc _ ‖z⁻¹ - _‖]
  apply add_le_add _ (mul_le_mul_of_nonneg_right (ratio_far hz hr) (norm_nonneg _))
  apply le_trans _ (h z hz)
  rw [gaussOp,norm_smul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (div_le_self (norm_nonneg _) h1) (norm_nonneg _)) (by positivity)

theorem regular_control {F : ℂ → Op ι} (hf : Differentiable ℂ F) (hb : mild F) :
    ∃ C : ℝ, ∀ t : ℝ, ∀ y ∈ low, ‖regular F (t+y*Complex.I)‖ ≤ C * (1+t^2)⁻¹ := by
  obtain ⟨C,hc,h⟩ := gauss_control hb
  let g := fun p : ℝ × ℝ => regular F (p.1+p.2*Complex.I)
  have h1 : ContinuousOn g (Set.Icc (-1) 1 ×ˢ low) := by
    intro p hp
    apply ContinuousAt.continuousWithinAt
    have he : (↑p.1+↑p.2*Complex.I).im ∈ low := by simpa using hp.2
    exact (regular_diff hf he).continuousAt.comp (f := fun q : ℝ × ℝ => (↑q.1+↑q.2*Complex.I)) (by fun_prop :
      ContinuousAt (fun p : ℝ × ℝ => (↑p.1+↑p.2*Complex.I)) p)
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod (show IsCompact low from isCompact_Icc)).exists_bound_of_continuousOn h1
  refine ⟨max (C + 2*‖F 0‖) (2*B),?_⟩
  intro t y hy
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity),mul_comm]
  rcases le_total 1 |t| with ht|ht
  · apply le_max_of_le_left
    have he : (↑t+↑y*Complex.I).im ∈ low := by simpa using hy
    have hh : 1 ≤ |(↑t+↑y*Complex.I).re| := by simpa
    simpa using regular_far h he hh
  · apply le_max_of_le_right
    have hg : ‖regular F (t+y*Complex.I)‖ ≤ B := hB (t,y) ⟨abs_le.mp ht,hy⟩
    exact mul_le_mul (by nlinarith [sq_abs t,abs_nonneg t]) hg (norm_nonneg _) (by norm_num)

end TwoD.B
