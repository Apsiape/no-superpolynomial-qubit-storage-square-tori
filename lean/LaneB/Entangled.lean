import LaneB.Insertion
import LaneB.Register
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ υ : Type} [Fintype τ] [DecidableEq τ] [Fintype υ] [DecidableEq υ]

def threadBell (τ : Type) [DecidableEq τ] (B : Op (υ × κ)) : Op (((υ × τ) × κ) × τ) :=
  Matrix.of fun i j =>
    if i.1.1.2 = i.2 ∧ j.1.1.2 = j.2 then B (i.1.1.1,i.1.2) (j.1.1.1,j.1.2) else 0

def padMiddle (τ : Type) [DecidableEq τ] (B : Op (υ × κ)) : Op ((υ × τ) × κ) :=
  Matrix.of fun i j => if i.1.2 = j.1.2 then B (i.1.1,i.2) (j.1.1,j.2) else 0

def threadMatrix (υ τ κ : Type) [DecidableEq υ] [DecidableEq τ] [DecidableEq κ] :
    Matrix (((υ × τ) × κ) × τ) (υ × κ) ℂ :=
  Matrix.of fun i j => if i.1.1.2 = i.2 then if (i.1.1.1,i.1.2) = j then 1 else 0 else 0

theorem thread_amp (B : Op (υ × κ)) : threadBell τ B =
    threadMatrix υ τ κ * B * (threadMatrix υ τ κ)ᴴ := by
  ext ⟨⟨⟨u,a⟩,i⟩,b⟩ ⟨⟨⟨v,c⟩,j⟩,l⟩
  by_cases h : a = b <;> by_cases h' : c = l <;>
    simp [threadBell,threadMatrix,Matrix.mul_apply,h,h']

theorem thread_mono {A B : Op (υ × κ)} (h : A ≤ B) : threadBell τ A ≤ threadBell τ B := by
  rw [thread_amp,thread_amp]
  exact amp_mono _ h

theorem thread_pos {B : Op (υ × κ)} (h : 0 ≤ B) : 0 ≤ threadBell τ B := by
  rw [thread_amp]
  exact (h.posSemidef.mul_mul_conjTranspose_same _).nonneg

theorem thread_trace (B : Op (υ × κ)) : trOut (threadBell τ B) = padMiddle τ B := by
  ext ⟨⟨u,a⟩,i⟩ ⟨⟨v,b⟩,j⟩
  by_cases h : a = b
  · simp [trOut,threadBell,padMiddle,h]
  · simp [trOut,threadBell,padMiddle,ite_and,h,Ne.symm h]

def actualExt (H : Op (υ × τ)) (G : Op κ) (B : Op (υ × κ)) :=
  amp (liftR τ (H ⊗ₖ G)) (threadBell τ B)

theorem actual_pos (H : Op (υ × τ)) (G : Op κ) {B : Op (υ × κ)} (h : 0 ≤ B) :
    0 ≤ actualExt H G B :=
  ((thread_pos h).posSemidef.mul_mul_conjTranspose_same _).nonneg

theorem actual_physical (H : Op (υ × τ)) (G : Op κ) (B : Op (υ × κ)) :
    trOut (actualExt H G B) = amp (H ⊗ₖ G) (padMiddle τ B) := by
  rw [actualExt,liftR,trOut_amp,thread_trace]

theorem actual_slice (B : Op (υ × κ)) (a b : τ) (i j : κ) (u v : υ) (c l : τ) :
    slice (reassoc (threadBell τ B)) (i,a) (j,b) (u,c) (v,l) =
      if c = a ∧ l = b then B (u,i) (v,j) else 0 := rfl

theorem actual_link (A : Op (υ × τ)) (B : Op (υ × κ)) (a b : τ) (i j : κ) :
    trace (slice (reassoc (threadBell τ B)) (i,a) (j,b) * A) = link A B (i,a) (j,b) := by
  simp only [trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,actual_slice,link_entry]
  simp [ite_and,ite_mul,mul_comm]

theorem actual_marginal (H : Op (υ × τ)) (G : Op κ) (B : Op (υ × κ)) :
    trFirst (reassoc (actualExt H G B)) = amp (liftR τ G) (link (Hᴴ*H) B) := by
  rw [actualExt,reassoc_amp,amp_kron,trFirst_amp]
  apply congrArg (amp _)
  ext ⟨i,a⟩ ⟨j,b⟩
  rw [trFirst_slice,slice_amp,amp,trace_mul_cycle,trace_mul_comm]
  exact actual_link _ _ _ _ _ _


end TwoD.B
