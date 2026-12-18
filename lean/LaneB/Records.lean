import LaneB.RecordBatch
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

variable {W : Alg e} {C ε η : ℝ} {s : Finset (Torus L)}

theorem index_loss (hn : 100 ∣ n) (a : GroupIdx n) (i : Label) (j : Torus n) :
    (members hn a)[i.val]? = some j → j ∈ singleLoss hn a i := by
  rw [members,List.getElem?_ofFn,singleLoss]
  split <;> simp <;> exact Eq.symm

attribute [local irreducible] TwoD.J.members

theorem records (he : Exterior g W f C) (hn : 100 ∣ n) :
    TwoD.J.Records g f hn := by
  intro ε η hε hη hε' hη' h a
  choose P hp using h
  exact recorded_law he hp (members_unique hn a) (members_count hn a)
    hε hη hε' hη' (singleLoss hn a) (index_loss hn a)


end TwoD.B
