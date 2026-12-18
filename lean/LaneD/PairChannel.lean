import LaneD.WideChannel
import LaneD.Routed
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

variable {τ υ : Type} [Fintype τ] [DecidableEq τ] [Fintype υ] [DecidableEq υ]

def parallelK (E : Channel ι κ) (F : Channel τ υ) (i : Fin E.count × Fin F.count) :=
  E.K i.1 ⊗ₖ F.K i.2

theorem parallel_pull (E : Channel ι κ) (F : Channel τ υ) (X : Op κ) (Y : Op υ) :
    pull (parallelK E F) (X ⊗ₖ Y) = (adjAct E X) ⊗ₖ (adjAct F Y) := by
  simp only [pull,Fintype.sum_prod_type,parallelK,conjTranspose_kronecker,← mul_kronecker_mul,
    adjAct,kron_sum_left,kron_sum_right]
  exact Finset.sum_comm

theorem adjAct_one (E : Channel ι κ) : adjAct E 1 = 1 := by simp [adjAct,E.tp]

theorem parallel_tp (E : Channel ι κ) (F : Channel τ υ) : pull (parallelK E F) 1 = 1 := by
  rw [← one_kronecker_one,parallel_pull,adjAct_one,adjAct_one,one_kronecker_one]

theorem parallel_channel (E : Channel ι κ) (F : Channel τ υ) :
    ∃ C : Channel (ι × τ) (κ × υ), ∀ X Y, adjAct C (X ⊗ₖ Y) =
      (adjAct E X) ⊗ₖ (adjAct F Y) := by
  let q := (Fintype.equivFin (Fin E.count × Fin F.count)).symm
  have ht : ∑ j, (parallelK E F (q j))ᴴ * parallelK E F (q j) = 1 := by
    rw [q.sum_comp (fun i => (parallelK E F i)ᴴ * parallelK E F i),← pull_one,parallel_tp]
  refine ⟨⟨_,fun j => parallelK E F (q j),ht⟩,fun X Y => ?_⟩
  rw [← parallel_pull]
  exact q.sum_comp (fun i => (parallelK E F i)ᴴ * (X ⊗ₖ Y) * parallelK E F i)

theorem paired_channel (E : Bool → Channel ι κ) :
    ∃ C : Channel (ι × ι) (κ × κ), ∀ b X, adjAct C (leg b X) = leg b (adjAct (E b) X) := by
  obtain ⟨C,hc⟩ := parallel_channel (E false) (E true)
  refine ⟨C,fun b X => ?_⟩
  cases b
  · change adjAct C (X ⊗ₖ (1 : Op κ)) = _
    rw [hc,adjAct_one]
    rfl
  · change adjAct C ((1 : Op κ) ⊗ₖ X) = _
    rw [hc,adjAct_one]
    rfl

end TwoD.D
