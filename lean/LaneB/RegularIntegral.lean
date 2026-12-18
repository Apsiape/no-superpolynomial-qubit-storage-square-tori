import LaneB.RegularBound
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem regular_integrable {F : ℂ → Op ι} (hf : Differentiable ℂ F) (hb : mild F)
    {y : ℝ} (hy : y ∈ low) : Integrable fun t : ℝ => regular F (t+y*Complex.I) := by
  obtain ⟨C,h⟩ := regular_control hf hb
  have hc : Continuous (fun t : ℝ => regular F (t+y*Complex.I)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have he : (↑t+↑y*Complex.I).im ∈ low := by simpa using hy
    exact (regular_diff hf he).continuousAt.comp (f := fun x : ℝ => (↑x+↑y*Complex.I)) (by fun_prop :
      ContinuousAt (fun t : ℝ => (↑t+↑y*Complex.I)) t)
  exact (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable
    (ae_of_all _ (fun t => h t y hy))

theorem regular_real_int {F : ℂ → Op ι} (hf : Differentiable ℂ F) (hb : mild F) :
    Integrable fun t : ℝ => regular F t := by
  simpa using regular_integrable hf hb (y := 0) (by norm_num [low])

theorem regular_shift {F : ℂ → Op ι} (hf : Differentiable ℂ F) (hb : mild F) :
    (∫ t : ℝ, regular F ((t:ℂ)-Complex.I/2)) = ∫ t : ℝ, regular F t := by
  obtain ⟨C,h⟩ := regular_control hf hb
  have ht : Tendsto (fun t : ℝ => C*(1+t^2)⁻¹) atTop (𝓝 0) := by
    have he : Tendsto (fun t : ℝ => 1+t^2) atTop atTop :=
      tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa using he.inv_tendsto_atTop.const_mul C
  have h1 (z : ℂ) (hz : z.im ∈ Set.uIcc (0:ℝ) (-1/2)) :
      DifferentiableAt ℂ (regular F) z := regular_diff hf (by rwa [low_eq])
  have h2 (t : ℝ) (y : ℝ) (hy : y ∈ Set.uIcc 0 (-1/2)) :
      ‖regular F (t+y*Complex.I)‖ ≤ C*(1+|t|^2)⁻¹ := by
    rw [sq_abs]
    exact h t y (by rwa [low_eq])
  have he := horizontal_strip _ _ h1 (regular_real_int hf hb)
    (regular_integrable hf hb (by norm_num [low])) _ ht h2
  simpa only [show ∀ t : ℝ, (t:ℂ) + ↑(-(1:ℝ)/2)*Complex.I = t-Complex.I/2 by
    intro t; push_cast; ring] using he

end TwoD.B
