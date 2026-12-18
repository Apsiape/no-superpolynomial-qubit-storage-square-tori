import LaneB.Gauge
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem comm_integrable {F : ℝ → Op ι} (hf : Integrable F) (U : Op ι) :
    Integrable (fun t => ‖bracket U (F t)‖) := ((leftM U - rightM U).integrable_comp hf).norm

theorem comm_integral {F : ℝ → Op ι} (hf : Integrable F) (U : Op ι) :
    ‖bracket U (∫ t, F t)‖ ≤ ∫ t, ‖bracket U (F t)‖ := by
  change ‖(leftM U - rightM U) (∫ t, F t)‖ ≤ _
  rw [← (leftM U - rightM U).integral_comp_comm hf]
  exact norm_integral_le_integral_norm _

theorem infl_integrable {F : ℝ → Alg d} (hf : Integrable F) (x : S) :
    Integrable (fun t => influence x (F t)) :=
  integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    comm_integrable hf (unitAt d x a b)

theorem infl_integral {F : ℝ → Alg d} (hf : Integrable F) (x : S) :
    influence x (∫ t, F t) ≤ ∫ t, influence x (F t) := by
  unfold influence
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ =>
    comm_integrable hf (unitAt d x a b))]
  apply Finset.sum_le_sum
  intro a _
  rw [integral_finsetSum _ (fun b _ => comm_integrable hf (unitAt d x a b))]
  exact Finset.sum_le_sum fun b _ => comm_integral hf _

theorem gauge_integrable (w : S → ℝ) {F : ℝ → Alg d} (hf : Integrable F) :
    Integrable (fun t => gauge w (F t)) := hf.norm.add (integrable_finsetSum _ fun x _ =>
      (infl_integrable hf x).const_mul (w x))

theorem gauge_integral {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) {F : ℝ → Alg d} (hf : Integrable F) :
    gauge w (∫ t, F t) ≤ ∫ t, gauge w (F t) := by
  unfold gauge weighted
  have h := fun x (_ : x ∈ (Finset.univ : Finset S)) => (infl_integrable hf x).const_mul (w x)
  rw [integral_add hf.norm (integrable_finsetSum _ h),integral_finsetSum _ h]
  apply add_le_add (norm_integral_le_integral_norm _) (Finset.sum_le_sum fun x _ => ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (infl_integral hf x) (hw x)

theorem gauge_integral_bound {w : S → ℝ} (hw : ∀ x, 0 ≤ w x)
    {F : ℝ → Alg d} (hf : Integrable F) {g : ℝ → ℝ} (hg : Integrable g)
    (h : ∀ᵐ t ∂volume, gauge w (F t) ≤ g t) :
    gauge w (∫ t, F t) ≤ ∫ t, g t :=
  (gauge_integral hw hf).trans (integral_mono_ae (gauge_integrable w hf) hg h)


end TwoD.B
