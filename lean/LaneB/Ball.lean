import Foundation
import Mathlib.Analysis.Complex.Schwarz
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def denomBall (a : ℝ) (x y : E) := ↑(1+2*a:ℝ) - innerSL ℂ x y

theorem denom_lower {a : ℝ} {x y : E} (ha : 0 < a) (hx : ‖x‖^2 ≤ 1+a) (hy : ‖y‖^2 ≤ 1+a) :
    a ≤ ‖denomBall a x y‖ ∧ ‖y-x‖^2 ≤ 2 * ‖denomBall a x y‖ := by
  have hn : ‖x-y‖^2 = ‖x‖^2 - 2 * (innerSL ℂ x y).re + ‖y‖^2 := norm_sub_sq (𝕜 := ℂ) x y
  have hh := Complex.re_le_norm (denomBall a x y)
  rw [denomBall,Complex.sub_re,Complex.ofReal_re] at hh
  rw [norm_sub_rev]
  unfold denomBall
  constructor <;> linarith [sq_nonneg ‖x-y‖]

theorem denom_upper {a : ℝ} {x : E} (ha : 0 < a) (hx : ‖x‖^2 ≤ 1+a) (hl : 1-a ≤ ‖x‖^2) :
    ‖denomBall a x x‖ ≤ 3*a := by
  rw [denomBall,innerSL_apply_apply,inner_self_eq_norm_sq_to_K]
  change ‖((1+2*a:ℝ):ℂ) - (↑‖x‖:ℂ)^2‖ ≤ 3*a
  rw [← Complex.ofReal_pow,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  rw [abs_le]
  constructor <;> linarith

theorem denom_comparison {a : ℝ} {x y : E}
    (ha : 0 < a) (hx : ‖x‖^2 ≤ 1+a) (hy : ‖y‖^2 ≤ 1+a) :
    ‖(denomBall a x y)⁻¹ • (y-x)‖ ≤ 2 / Real.sqrt a := by
  obtain ⟨hd,he⟩ := denom_lower ha hx hy
  rw [norm_smul,norm_inv,inv_mul_le_iff₀ (ha.trans_le hd),← mul_div_assoc,
    le_div_iff₀ (Real.sqrt_pos.mpr ha)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt ha.le,mul_pow]
  nlinarith [mul_le_mul he hd ha.le (by positivity)]

theorem ball_deriv {f : ℂ → E} (hf : Differentiable ℂ f) {c : ℂ} {R a : ℝ}
    (hr : 0 < R) (ha : 0 < a) (hu : ∀ z ∈ Metric.ball c R, ‖f z‖^2 ≤ 1+a)
    (hl : 1-a ≤ ‖f c‖^2) :
    ‖deriv f c‖ ≤ 6 * Real.sqrt a / R := by
  let d := fun z => denomBall a (f c) (f z)
  let g := fun z => (d z)⁻¹ • (f z-f c)
  have hc : c ∈ Metric.ball c R := Metric.mem_ball_self hr
  have he (z : ℂ) (hz : z ∈ Metric.ball c R) : d z ≠ 0 :=
    norm_pos_iff.mp (ha.trans_le (denom_lower ha (hu c hc) (hu z hz)).1)
  have hd : Differentiable ℂ d := differentiable_const _ |>.sub ((innerSL ℂ (f c)).differentiable.comp hf)
  have hg : DifferentiableOn ℂ g (Metric.ball c R) := by
    intro z hz
    exact (((hd z).inv (he z hz)).smul ((hf z).sub_const _)).differentiableWithinAt
  have h0 : g c = 0 := by simp [g]
  have h1 : Set.MapsTo g (Metric.ball c R) (Metric.closedBall (g c) (2 / Real.sqrt a)) := by
    intro z hz
    rw [Metric.mem_closedBall,h0,dist_zero_right]
    exact denom_comparison ha (hu c hc) (hu z hz)
  have h2 := Complex.norm_deriv_le_div_of_mapsTo_ball hg h1 hr
  have h3 := ((hd c).hasDerivAt.inv (he c hc)).smul ((hf c).hasDerivAt.sub_const (f c))
  have h4 : deriv g c = (d c)⁻¹ • deriv f c := by
    have heq := h3.deriv
    simp only [sub_self,smul_zero,add_zero] at heq
    exact heq
  rw [h4,norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr (he c hc))] at h2
  apply h2.trans
  apply (mul_le_mul_of_nonneg_right (denom_upper ha (hu c hc) hl)
    (by positivity : 0 ≤ 2 / Real.sqrt a / R)).trans_eq
  have hq := Real.sq_sqrt ha.le
  field_simp
  nlinarith

end TwoD.B
