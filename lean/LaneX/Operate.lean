import LaneX.Three
import LaneB.Protected
import LaneB.CutMarginals

noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.X
open TwoD.B
open TwoD.J (Mesh Slots doubled drawn route layers original)

set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z m : ℕ} {r J β C c A B H Q q : ℝ} {t : PerRates}

set_option maxHeartbeats 480000


open TwoD.J (quad)
set_option maxHeartbeats 520000
variable {τ ρ : Type} [Fintype τ] [DecidableEq τ] [Fintype ρ] [DecidableEq ρ]

def lineUp (τ ι κ ρ : Type) :
    (((τ × ι) × κ) × ρ) ≃ (τ × ((ι × κ) × ρ)) where
  toFun x := (x.1.1.1,((x.1.1.2,x.1.2),x.2))
  invFun x := (((x.1,x.2.1.1),x.2.1.2),x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def oldPart (X : Op (τ × ((ι × κ) × ρ))) :=
  trOut (trOut (inBasis (lineUp τ ι κ ρ) X))

def sew (R : Channel κ (κ × ρ)) (X : Op (τ × ((ι × κ) × ρ))) :=
  inBasis (lineUp τ ι κ ρ).symm
    (unassoc (rightAct R (trOut (inBasis (lineUp τ ι κ ρ) X))))

theorem sew_pos (R : Channel κ (κ × ρ)) {X : Op (τ × ((ι × κ) × ρ))} (hx : 0 ≤ X) :
    0 ≤ sew R X := by
  have ht : 0 ≤ inBasis (lineUp τ ι κ ρ) X := (hx.posSemidef.submatrix _).nonneg
  have hu := rightAct_pos R (trOut_pos ht)
  exact ((hu.posSemidef.submatrix _).submatrix _).nonneg

theorem sew_old (R : Channel κ (κ × ρ)) (X : Op (τ × ((ι × κ) × ρ))) :
    oldPart (sew R X) = oldPart X := by
  rw [oldPart,sew,inBasis_back,oldPart]
  generalize trOut (inBasis (lineUp τ ι κ ρ) X) = W
  rw [← rightAct_out R W]
  ext i j
  simp only [trOut,of_apply,Fintype.sum_prod_type,unassoc,submatrix_apply]

theorem sew_new (R : Channel κ (κ × ρ)) (X : Op (τ × ((ι × κ) × ρ))) :
    trFirst (sew R X) = unassoc (rightAct R (trOut (trFirst X))) := by
  ext ⟨⟨i,z⟩,y⟩ ⟨⟨j,w⟩,t⟩
  let F := trOut (inBasis (lineUp τ ι κ ρ) X)
  change (∑ a : τ, R.act (subBlock F (a,i) (a,j)) (z,y) (w,t)) =
    R.act (subBlock (trOut (trFirst X)) i j) (z,y) (w,t)
  rw [← Matrix.sum_apply,channel_sum]
  have he : (∑ a : τ, subBlock F (a,i) (a,j)) = subBlock (trOut (trFirst X)) i j := by
    ext z w
    simp only [Matrix.sum_apply,subBlock,F,trOut,trFirst,of_apply,inBasis,submatrix_apply,
      lineUp,Equiv.coe_fn_mk]
    exact Finset.sum_comm
  rw [he]

theorem trace_basis (q : κ ≃ ι) (A : Op ι) : trace (inBasis q A) = trace A :=
  Equiv.sum_comp q (fun i => A i i)

theorem trace_out (X : Op (ι × κ)) : trace (trOut X) = trace X := by
  simp [Matrix.trace,trOut,Fintype.sum_prod_type]

theorem trace_first (X : Op (ι × κ)) : trace (trFirst X) = trace X := by
  simp [Matrix.trace,trFirst,Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem trace_on_right (X : Op (ι × κ)) (A : Op κ) :
    trace (X*((1 : Op ι) ⊗ₖ A)) = trace (trFirst X * A) := by
  rw [← trace_first]
  have he : trFirst (X * ((1 : Op ι) ⊗ₖ A)) = trFirst X * A := by
    ext i j
    simp [trFirst,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,Finset.sum_mul]
    exact Finset.sum_comm
  rw [he]

theorem trace_on_left (X : Op (ι × κ)) (A : Op ι) :
    trace (X * liftR κ A) = trace (trOut X * A) := by
  rw [← trace_out,liftR,trOut_right]

theorem quad_basis (q : κ ≃ ι) (X A : Op ι) : quad (inBasis q X) (inBasis q A) = quad X A := by
  rw [quad,← inBasis_adj,← inBasis_mul,← inBasis_mul,trace_basis,quad]

theorem quad_new (X : Op (ι × κ)) (A : Op κ) :
    quad X ((1 : Op ι) ⊗ₖ A) = quad (trFirst X) A := by
  rw [quad,conjTranspose_kronecker,conjTranspose_one,← mul_kronecker_mul,one_mul,
    trace_on_right,quad]

theorem quad_old (X : Op (τ × ((ι × κ) × ρ))) (A : Op (τ × ι)) :
    quad (inBasis (lineUp τ ι κ ρ) X) (liftR ρ (liftR κ A)) = quad (oldPart X) A := by
  rw [quad,← lift_adj,← lift_mul,trace_on_left,← lift_adj,← lift_mul,trace_on_left,quad,oldPart]

end TwoD.X
