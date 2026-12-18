import LaneD.Monitor
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {k N : ℕ} {δ ε T a v : ℝ}
variable {τ υ : Type} [Fintype τ] [DecidableEq τ] [Fintype υ] [DecidableEq υ]

theorem adj_tensor (Q : Channel ι κ) (X : Op κ) (Y : Op τ) :
    amplify (adjAct Q) (X ⊗ₖ Y) = (adjAct Q X) ⊗ₖ Y := by
  have hb {σ : Type} (Z : Op σ) (i j : τ) : block (Z ⊗ₖ Y) i j = Y i j • Z := by
    ext a b
    simp only [block,of_apply,kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul]
    exact mul_comm _ _
  apply block_ext
  intro i j
  rw [block_amplify,hb,hb]
  simp only [adjAct,Matrix.mul_smul,Matrix.smul_mul,Finset.smul_sum]

def Saves (Q : Channel ι Bit) (C : Channel (ι × ι) (ι × Bit)) :=
  ∀ b (X : Op Bit), adjAct C (amplify (adjAct Q) (leg b X)) = leg b (adjAct Q X)

theorem save_channel (Q : Channel ι Bit) : ∃ C, Saves Q C := by
  obtain ⟨I,_,hi⟩ := from_unitary (one_mem (unitary (Op ι)))
  have he (X) : adjAct I X = X := by rw [hi,conjTranspose_one,one_mul,mul_one]
  obtain ⟨C,hc⟩ := parallel_channel I Q
  refine ⟨C,fun b X => ?_⟩
  cases b
  · change adjAct C (amplify (adjAct Q) (X ⊗ₖ (1:Op Bit))) = _
    rw [adj_tensor,hc,adjAct_one,he]
    rfl
  · change adjAct C (amplify (adjAct Q) ((1:Op Bit) ⊗ₖ X)) = _
    rw [adj_tensor,hc,adjAct_one,he]
    rfl

theorem stack_pull (Q : Channel ι Bit) (T : Op (Bit × Outputs (k+1))) (x y : Outputs k) :
    block (inBasis (stack ι k) (amplify (adjAct Q) T)) x y =
      amplify (adjAct Q) (block (inBasis (stack Bit k) T) x y) := rfl

theorem saved_pull {Q : Channel ι Bit} {C : Channel (ι × ι) (ι × Bit)} (hc : Saves Q C)
    {T : Op (Bit × Outputs (k+1))} {X : Op (Bit × Outputs k)} {b : Bool}
    (he : inBasis (stack Bit k) T = readLeg b X) :
    amplify (adjAct C) (inBasis (stack ι k) (amplify (adjAct Q) T)) =
      readLeg b (amplify (adjAct Q) X) := by
  apply block_ext
  intro i j
  rw [block_amplify,stack_pull,he]
  exact hc b (block X i j)

end TwoD.D
