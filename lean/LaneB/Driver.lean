import LaneB.GaugePath
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


def padCost (d : Sites S) (w W : S → ℝ) :=
  ∑ x, (W x - w x) * (2*(d.dim x:ℝ)^2)

theorem pad_weight {w W : S → ℝ} (hle : ∀ x, w x ≤ W x) (E : Alg d) :
    weighted W E ≤ weighted w E + padCost d w W * ‖E‖ := by
  rw [weighted,weighted,padCost,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [mul_assoc (W x-w x)]
  have he := mul_le_mul_of_nonneg_left (influence_bound (x := x) le_rfl E)
    (sub_nonneg.mpr (hle x))
  linarith

theorem pad_driver {w W : S → ℝ} (hw : ∀ x, 0 ≤ w x) (hle : ∀ x, w x ≤ W x)
    {h : Interaction d} {v V : ℝ} (hv : 0 ≤ v) (hh : Velocity h W v)
    (hm : v ≤ V) (hc : v * padCost d w W ≤ V) : Driven w (energy h) V := by
  intro E
  have hw' := fun x => (hw x).trans (hle x)
  have ht : (∑ x, w x * drift x (energy h) E) ≤ ∑ x, W x * drift x (energy h) E :=
    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hle x)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
  apply (ht.trans (weighted_drift W hw' h E hh)).trans
  apply (mul_le_mul_of_nonneg_left (pad_weight hle E) hv).trans
  rw [gauge,mul_add,mul_add,mul_comm V ‖E‖,add_comm (‖E‖*V),← mul_assoc v (padCost _ _ _),
    mul_comm ‖E‖]
  exact add_le_add (mul_le_mul_of_nonneg_right hm
    (Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (influence_nn x E)))
    (mul_le_mul_of_nonneg_right hc (norm_nonneg E))

theorem driver_right {w : S → ℝ} {A R : Alg d} {v : ℝ} (ha : Driven w A v)
    (hr : ∀ x, w x ≠ 0 → Miss x R) : Driven w (A+R) v := by
  intro E
  apply le_trans _ (ha E)
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : w x = 0
  · simp [hx]
  have he (a b : Local d x) : bracket (unitAt d x a b) (A+R) = bracket (unitAt d x a b) A := by
    rw [bracket,mul_add,add_mul,(hr x hx a b).eq,add_sub_add_right_eq_sub,bracket]
  simp only [drift,he]

theorem driver_eq {w : S → ℝ} {A B : Alg d} {v : ℝ} (ha : Driven w A v)
    (hr : ∀ x, w x ≠ 0 → Miss x (B-A)) : Driven w B v := by
  simpa only [add_sub_cancel] using driver_right ha hr

theorem driver_scale {w : S → ℝ} {A : Alg d} {v : ℝ} (ha : Driven w A v)
    (c : ℝ) : Driven w (c • A) (|c| * v) := by
  intro E
  apply le_trans (b := |c| * ∑ x, w x * drift x A E)
  · apply le_of_eq
    simp only [drift,bracket,Matrix.mul_smul,Matrix.smul_mul,← smul_sub,
      norm_smul,Real.norm_eq_abs,Finset.mul_sum,mul_left_comm |c|]
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ha E) (abs_nonneg _)


end TwoD.B
