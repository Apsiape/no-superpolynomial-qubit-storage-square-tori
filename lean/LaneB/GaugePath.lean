import LaneB.Gauge
import LaneB.Velocity
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


def Driven (w : S → ℝ) (H : Alg d) (v : ℝ) :=
  ∀ E, (∑ x, w x * drift x H E) ≤ v * gauge w E

theorem driven_neg {w : S → ℝ} {H : Alg d} {v : ℝ} (hd : Driven w H v) :
    Driven w (-H) v := by
  intro E
  simpa only [drift,bracket,mul_neg,neg_mul,← neg_sub',norm_neg] using hd E

theorem driven_forward {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) {H : Alg d} {v : ℝ}
    (hh : H.IsHermitian) (hd : Driven w H v) (E : Alg d) {t : ℝ} (ht : 0 ≤ t) :
    gauge w (evolve H E t) ≤ gauge w E * Real.exp (v*t) := by
  have hc : Continuous (evolve H E) :=
    continuous_iff_continuousAt.mpr fun u => (evolve_deriv _ _ u).continuousAt
  have h : gauge w (evolve H E t) ≤ gauge w (evolve H E 0) * Real.exp (v*(t-0)) := by
    apply slope_gronwall (f := fun r => gauge w (evolve H E r)) ht
      ((gauge_cont w).comp hc).continuousOn
    intro x _
    obtain ⟨g,hg,hg'⟩ := weighted_slope hh (evolve_deriv H E x) w hw
    refine ⟨_,⟨g,hg,?_⟩,hd _⟩
    simpa only [gauge,evolve_norm hh,add_sub_add_left_eq_sub] using hg'
  simpa only [evolve_zero,sub_zero] using h

theorem driven_evolve {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) {H : Alg d} {v : ℝ}
    (hh : H.IsHermitian) (hd : Driven w H v) (E : Alg d) (t : ℝ) :
    gauge w (evolve H E t) ≤ gauge w E * Real.exp (v*|t|) := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]; exact driven_forward hw hh hd _ h
  · rw [abs_of_nonpos h]
    have he : evolve H E t = evolve (-H) E (-t) := by
      simpa using evolve_change H E (-1) (-t)
    rw [he]
    exact driven_forward hw hh.neg (driven_neg hd) _ (neg_nonneg.mpr h)

theorem weighted_comm (w : S → ℝ) (hw : ∀ x, 0 ≤ w x) (H E : Alg d) :
    weighted w (bracket H E) ≤
      (∑ x, w x * drift x H E) + 2*‖H‖ * weighted w E := by
  unfold weighted
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_left_comm (2*‖H‖),← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw x)
  simp only [drift,influence,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  rw [show ∀ U : Alg d, bracket U (bracket H E) =
    bracket (bracket U H) E + bracket H (bracket U E) by
      intro U; unfold bracket; noncomm_ring]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (bracket_norm _ _))

theorem driven_comm {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) {H : Alg d} {v : ℝ}
    (hd : Driven w H v) (E : Alg d) :
    gauge w (Complex.I • bracket H E) ≤ (2*‖H‖+v)*gauge w E := by
  rw [gauge_smul,Complex.norm_I,one_mul]
  apply (add_le_add (bracket_norm H E) (weighted_comm w hw H E)).trans
  have h := hd E
  unfold gauge at *
  linarith


end TwoD.B
