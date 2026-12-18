import LaneJ.Inputs
import LaneJ.Four

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {L n h : ℕ} {g : Mesh L n h} {hn : 100 ∣ n} {d : Sites (Torus L)}
set_option maxHeartbeats 800000

variable {δ : ℝ}

theorem unit_nonneg (hd : 0 ≤ δ) (hu : δ ≤ 1) (j : RecIdx) : 0 ≤ unitLaw δ j := by
  unfold unitLaw
  split
  · exact hd
  · exact mul_nonneg (sub_nonneg.mpr hu) (by positivity)

theorem unitLaw_sum (δ : ℝ) : ∑ j, unitLaw δ j = 1 := by
  rw [Fintype.sum_option]
  simp only [unitLaw,ite_true,reduceCtorEq,ite_false,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem law_sum (n : ℕ) (δ : ℝ) : ∑ r : RecordVec n, law δ r = 1 := by
  rw [show (∑ r : RecordVec n, law δ r) =
      ∏ _i : GroupIdx n, ∑ j, unitLaw δ j from
    (Fintype.prod_sum (κ := fun _ : GroupIdx n => RecIdx) (fun _ j => unitLaw δ j)).symm]
  simp only [unitLaw_sum,Finset.prod_const_one]

theorem law_nonneg (hd : 0 ≤ δ) (hu : δ ≤ 1) (r : RecordVec n) : 0 ≤ law δ r :=
  Finset.prod_nonneg fun _ _ => unit_nonneg hd hu _

theorem product_event {S T : Type} [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
    (w : T → ℝ) (hw : ∑ j, w j = 1) (i : S) (y : T) :
    ∑ r : S → T, (if r i = y then ∏ j, w (r j) else 0) = w y := by
  let f (j : S) (z : T) := if j = i ∧ z ≠ y then 0 else w z
  have he (r : S → T) : (if r i = y then ∏ j, w (r j) else 0) = ∏ j, f j (r j) := by
    split_ifs with h
    · exact Finset.prod_congr rfl fun j _ => by by_cases hj : j = i <;> simp [f,hj,h]
    · exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [f,h])).symm
  simp_rw [he]
  rw [← Fintype.prod_sum (κ := fun _ : S => T) f, Finset.prod_eq_single i]
  · rw [Finset.sum_eq_single y]
    · simp [f]
    · intro z _ hz; simp [f,hz]
    · simp
  · intro j _ hj; simp [f,hj,hw]
  · simp

def flaggedAny (r : RecordVec n) := ∃ i, r i = none

theorem whole_cost {N : ℝ} (hd : 0 ≤ δ) (hu : δ ≤ 1) (hn : (Fintype.card (GroupIdx n):ℝ) ≤ N) :
    ∑ r : RecordVec n, (if flaggedAny r then law δ r else 0) ≤ N*δ := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hn hd)
  apply union_cost (fun r i => if r i = none then law δ r else 0)
  · intro r
    have h (j : GroupIdx n) (_ : j ∈ Finset.univ) : 0 ≤ if r j = none then law δ r else 0 :=
      by split <;> [exact law_nonneg hd hu r; exact le_rfl]
    split_ifs with hr
    · obtain ⟨i,hi⟩ := hr
      simpa only [hi,ite_true] using Finset.single_le_sum h (Finset.mem_univ i)
    · exact Finset.sum_nonneg h
  · intro j
    exact (product_event _ (unitLaw_sum δ) j none).le

end TwoD.J
