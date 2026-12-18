import LaneB.Contour
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.RemovableSingularity
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem horizontal_strip (F : ℂ → E) (b : ℝ) (hd : ∀ z : ℂ, z.im ∈ Set.uIcc 0 b → DifferentiableAt ℂ F z)
    (hl : Integrable fun t : ℝ => F t)
    (hu : Integrable fun t : ℝ => F (t+b*Complex.I))
    (g : ℝ → ℝ) (ht : Tendsto g atTop (𝓝 0))
    (h : ∀ T : ℝ, ∀ y ∈ Set.uIcc 0 b, ‖F (T+y*Complex.I)‖ ≤ g |T|) :
    (∫ t : ℝ, F (t+b*Complex.I)) = ∫ t : ℝ, F t := by
  let A := fun T : ℝ => ∫ t : ℝ in -T..T, F t
  let B := fun T : ℝ => ∫ t : ℝ in -T..T, F (t + b * Complex.I)
  have eq (T : ℝ) : A T - B T + Complex.I • side F b T - Complex.I • side F b (-T) = 0 := by
    have hc := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F (-T)
      (T+b*Complex.I) (by
        intro z hz
        refine (hd z ?_).differentiableWithinAt
        simpa using hz.2)
    simp only [Complex.neg_im, Complex.ofReal_im, neg_zero, Complex.ofReal_zero, zero_mul,
      add_zero, Complex.neg_re, Complex.ofReal_re, Complex.add_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.I_im, sub_zero, Complex.add_im, Complex.mul_im,
      mul_one, zero_add, Complex.ofReal_neg] at hc
    simpa only [A,B,side,Complex.ofReal_neg] using hc
  have ha : Tendsto A atTop (𝓝 (∫ t : ℝ, F t)) :=
    intervalIntegral_tendsto_integral hl tendsto_neg_atTop_atBot tendsto_id
  have hb : Tendsto B atTop (𝓝 (∫ t : ℝ, F (t+b*Complex.I))) :=
    intervalIntegral_tendsto_integral hu tendsto_neg_atTop_atBot tendsto_id
  obtain ⟨hr,hl'⟩ := side_decay F b g ht h
  have ht' := ((ha.sub hb).add (hr.const_smul Complex.I)).sub (hl'.const_smul Complex.I)
  have hz := tendsto_nhds_unique ht' (show Tendsto _ _ (𝓝 (0:E)) from
    (tendsto_const_nhds (x := (0:E))).congr' (Eventually.of_forall fun t => (eq t).symm))
  symm
  simpa only [smul_zero,add_zero,sub_zero,sub_eq_zero] using hz

end TwoD.B
