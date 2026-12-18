import LaneB.Protected
import LaneB.Insertion
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [Fintype τ] [DecidableEq τ]

def sideX (X : Op (ι × (κ × τ))) : Op (ι × κ) := trOut (unassoc X)

def exchange (X : Op (ι × (κ × τ))) : Op (ι × (τ × κ)) :=
  X.submatrix (fun i => (i.1,i.2.swap)) (fun i => (i.1,i.2.swap))

def sideY (X : Op (ι × (κ × τ))) : Op (ι × τ) := sideX (exchange X)

theorem exchange_pos {X : Op (ι × (κ × τ))} (h : 0 ≤ X) : 0 ≤ exchange X :=
  (h.posSemidef.submatrix _).nonneg

theorem sideX_entry (X : Op (ι × (κ × τ))) (i j : ι) (a b : κ) :
    sideX X (i,a) (j,b) = ∑ c, X (i,a,c) (j,b,c) := rfl

theorem sideY_entry (X : Op (ι × (κ × τ))) (i j : ι) (a b : τ) :
    sideY X (i,a) (j,b) = ∑ c, X (i,c,a) (j,c,b) := rfl

theorem tr_sideX (X : Op (ι × (κ × τ))) : trOut (sideX X) = trOut X := by
  ext i j
  simp only [trOut,of_apply,sideX_entry,Fintype.sum_prod_type]

theorem tr_sideY (X : Op (ι × (κ × τ))) : trOut (sideY X) = trOut X := by
  ext i j
  simp only [trOut,of_apply,sideY_entry,Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem trOut_add (A B : Op (ι × κ)) : trOut (A+B) = trOut A + trOut B := by
  ext i j
  simp [trOut,Finset.sum_add_distrib]

theorem trOut_sub (A B : Op (ι × κ)) : trOut (A-B) = trOut A - trOut B := by
  ext i j
  simp [trOut,Finset.sum_sub_distrib]

theorem trOut_slack (z : ℝ) (T U : Op (ι × κ)) :
    trOut (slack z T U) = slack z (trOut T) (trOut U) := by
  rw [slack,trOut_sub,trOut_smul,trOut_smul,slack]

theorem common_exterior {z : ℝ} {S : Op (ι × (κ × τ))} {A : Op (ι × κ)} {B : Op (ι × τ)}
    (he : trOut A = trOut B) (h : Close z (sideX S) A) :
    Close z (trOut S) (trOut B) := by
  rw [← he,← tr_sideX S]
  exact close_trOut h

theorem opposite_error {z : ℝ} {S : Op (ι × (κ × τ))} {A : Op (ι × κ)} {B : Op (ι × τ)}
    (he : trOut A = trOut B) (h : Close z (sideY S) B) :
    Close z (trOut (sideX S)) (trOut A) := by
  rw [he,tr_sideX,← tr_sideY S]
  exact close_trOut h


end TwoD.B
