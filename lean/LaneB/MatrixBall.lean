import LaneB.Ball
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def evalVec (x : EuclideanSpace ℂ ι) : Op ι →L[ℂ] EuclideanSpace ℂ ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)) A x
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }

theorem eval_norm (x : EuclideanSpace ℂ ι) (hx : ‖x‖ = 1) (A : Op ι) :
    ‖evalVec x A‖ ≤ ‖A‖ := by
  simpa only [hx,Matrix.l2_opNorm_toEuclideanCLM,mul_one] using!
    ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)) A).le_opNorm x

theorem eval_lower {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℂ ι) (hx : ‖x‖ = 1)
    {A B : Op ι} (he : B * A = 1) (hb : ‖B‖^2 ≤ 1+a) :
    1-a ≤ ‖evalVec x A‖^2 := by
  have h1 := ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)) B).le_opNorm ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)) A x)
  rw [Matrix.l2_opNorm_toEuclideanCLM,← mul_apply_eq_comp,← map_mul,he,map_one,
    one_apply_eq_self,hx] at h1
  change 1 ≤ ‖B‖ * ‖evalVec x A‖ at h1
  have h2 := pow_le_pow_left₀ zero_le_one h1 2
  rw [one_pow,mul_pow] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+a)
  nlinarith

theorem matrix_deriv {f : ℂ → Op ι} (hf : Differentiable ℂ f) {c : ℂ} {R a : ℝ}
    (hr : 0 < R) (ha : 0 < a) (hu : ∀ z ∈ Metric.ball c R, ‖f z‖^2 ≤ 1+a)
    {B : Op ι} (he : B * f c = 1) (hb : ‖B‖^2 ≤ 1+a) :
    ‖deriv f c‖ ≤ 6 * Real.sqrt a / R := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  have hd := (evalVec x).differentiable.comp hf
  have h1 (z : ℂ) (hz : z ∈ Metric.ball c R) : ‖(evalVec x ∘ f) z‖^2 ≤ 1+a :=
    (pow_le_pow_left₀ (norm_nonneg _) (eval_norm x hx (f z)) 2).trans (hu z hz)
  have h2 := ball_deriv hd hr ha h1 (eval_lower ha x hx he hb)
  rw [((evalVec x).hasFDerivAt.comp_hasDerivAt c (hf c).hasDerivAt).deriv] at h2
  exact h2

end TwoD.B
