import LaneB.RowBatch

/- Adapted from the accepted lane A, J4, LaneJ/LocalBlock.lean. -/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {s t u v : Finset S} {A B X Y : Alg d}
variable {I : Type} {w : I → Finset S} {is : List I}

variable {D U V A' B' : I → Alg d} {e r : ℝ}
set_option maxHeartbeats 1200000

def labelPay (D U : I → Alg d) (is : List I) (i : Fin (is.length+1)) :=
  unitWeight is.length • pay D U is i

def localJoint (u v : Finset S) (D U V A B : I → Alg d) (is : List I) :=
  table is.length (is.map fun i => piece v u (D i) (U i) (V i) (A i) (B i))

theorem local_transpose (u v : Finset S) (D U V A B : I → Alg d)
    (is : List I) (i j : Fin (is.length+1)) :
    localJoint u v D U V A B is i j = localJoint v u D V U B A is j i := by
  have h : is.map (fun x => piece u v (D x) (V x) (U x) (B x) (A x)) =
      (is.map (fun x => piece v u (D x) (U x) (V x) (A x) (B x))).map flipTile := by
    rw [List.map_map]; rfl
  rw [localJoint,localJoint,h,table,table,joint_flip]

theorem left_table (hs : is.Pairwise fun i j => Disjoint (w i) (w j))
    (h : ∀ i ∈ is, PatchPair (w i) v u e r (D i) (U i) (V i) (A' i) (B' i))
    (he : 0 ≤ e) (hr : 0 ≤ r) (hsr : price is.length*r ≤ 1) (hse : price is.length*e ≤ 1)
    (i : Fin (is.length+1)) :
    Close (cost (price is.length*e) is.length)
      (∑ j, keep d v (localJoint u v D U V A' B' is i j)) (labelPay D U is i) := by
  have ht := table_row (p := fun i => piece v u (D i) (U i) (V i) (A' i) (B' i))
    (q := fun i => rowFace v (D i) (U i) (B' i)) hs
    (fun x hx => patch_row (h x hx) he hr hsr hse)
    (mul_nonneg (le_trans zero_le_one (price_ge _)) he) i
  rw [pay_eq] at ht
  exact ht

theorem local_positive (hs : is.Pairwise fun i j => Disjoint (w i) (w j))
    (h : ∀ i ∈ is, PatchPair (w i) v u e r (D i) (U i) (V i) (A' i) (B' i))
    (he : 0 ≤ e) (hr : 0 ≤ r) (hsr : price is.length*r ≤ 1) (hse : price is.length*e ≤ 1)
    (i j : Fin (is.length+1)) :
    (localJoint u v D U V A' B' is i j).PosSemidef ∧
    (labelPay D U is i).PosSemidef := by
  have hb : 0 ≤ bias is.length := by unfold bias; positivity
  have ht := joint_error (p := fun i => piece v u (D i) (U i) (V i) (A' i) (B' i))
    (r := fun i => rowFace v (D i) (U i) (B' i)) hs
    (fun x hx => patch_row (h x hx) he hr hsr hse)
    (mul_nonneg (le_trans zero_le_one (price_ge _)) he) _ _ hb hb le_rfl le_rfl i j
  rw [pay_eq] at ht
  have h0 := (unit_pos is.length).le
  exact ⟨((Matrix.nonneg_iff_posSemidef.mp ht.pos).smul h0).smul h0,
    (Matrix.nonneg_iff_posSemidef.mp ht.estimate.pt).smul h0⟩

end TwoD.B
