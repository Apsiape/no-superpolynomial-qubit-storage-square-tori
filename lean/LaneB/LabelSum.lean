import LaneJ.Inputs
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [Nonempty R]

def labelSwap (i : I) : ((I → R) × R) ≃ ((I → R) × R) :=
  Equiv.mk (fun p => (Function.update p.1 i p.2,p.1 i))
    (fun p => (Function.update p.1 i p.2,p.1 i))
    (by intro p; simp) (by intro p; simp)

theorem sum_by_label (i : I) (A B : (I → R) → ℝ)
    (h : ∀ r : I → R, ∑ t, A (Function.update r i t) = ∑ t, B (Function.update r i t)) :
    ∑ r, A r = ∑ r, B r := by
  have he (f : (I → R) → ℝ) :
      (∑ r : I → R, ∑ t, f (Function.update r i t)) = (Fintype.card R : ℝ) * ∑ r, f r := by
    have hu := Equiv.sum_comp (labelSwap (R := R) i) (fun p => f p.1)
    simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      ← Finset.mul_sum] at hu
    exact hu
  have hp : 0 < (Fintype.card R : ℝ) := by exact_mod_cast Fintype.card_pos
  apply mul_left_cancel₀ hp.ne'
  rw [← he,← he]
  exact Finset.sum_congr rfl fun r _ => h r

def pairUpdate (a : GroupIdx n) (j : JointIdx n) (x y : RecIdx) : JointIdx n :=
  (Function.update j.1 a x,Function.update j.2 a y)

theorem sum_pairs (a : GroupIdx n) (A B : JointIdx n → ℝ)
    (h : ∀ j, ∑ x, ∑ y, A (pairUpdate a j x y) = ∑ x, ∑ y, B (pairUpdate a j x y)) :
    ∑ j, A j = ∑ j, B j := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_by_label a
  intro r
  rw [Finset.sum_comm,Finset.sum_comm (f := fun x t => B (Function.update r a x,t))]
  apply sum_by_label a
  intro t
  rw [Finset.sum_comm,Finset.sum_comm (f := fun y x => B (Function.update r a x,Function.update t a y))]
  exact h (r,t)

theorem unit_sum_law (δ : ℝ) : ∑ i, unitLaw δ i = 1 := by
  rw [Fintype.sum_option]
  have he (j : Label) : unitLaw δ (some j) = (1-δ) * ((10000:ℝ)+1)⁻¹ := rfl
  simp_rw [he]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change δ + _ = _
  rw [Fintype.card_fin]
  push_cast
  ring

theorem joint_total (δ : ℝ) (n : ℕ) : (∑ r : RecordVec n, law δ r) = 1 := by
  simp only [law,← Fintype.prod_sum,unit_sum_law,Finset.prod_const_one]

theorem unit_nonneg {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1) (i : RecIdx) : 0 ≤ unitLaw δ i := by
  have h := sub_nonneg.mpr hd'
  unfold unitLaw
  split <;> positivity

theorem law_nonneg {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1) (r : RecordVec n) : 0 ≤ law δ r :=
  Finset.prod_nonneg fun i _ => unit_nonneg hd hd' _


end TwoD.B
