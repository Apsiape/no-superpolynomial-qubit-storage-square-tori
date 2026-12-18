import LaneB.Insertion
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ υ ρ μ : Type} [Fintype τ] [DecidableEq τ] [Fintype υ] [DecidableEq υ]
  [Fintype ρ] [DecidableEq ρ] [Fintype μ] [DecidableEq μ]

theorem link_blocks (A : Op (υ × τ)) (B : Op (υ × κ)) :
    link A B = ∑ u, ∑ v, subBlock B u v ⊗ₖ (subBlock A v u)ᵀ := by
  ext i j
  simp [link,Matrix.sum_apply,subBlock,mul_comm]

theorem subBlock_amp (A : Op (υ × τ)) (H : Op τ) (u v : υ) :
    subBlock (amp ((1 : Op υ) ⊗ₖ H) A) u v = amp H (subBlock A u v) := by
  ext i j
  simp [amp,subBlock,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,apply_ite]

theorem trans_amp (X H : Op ι) : (amp H X)ᵀ = amp Hᴴᵀ Xᵀ := by
  rw [amp,transpose_mul,transpose_mul,amp,Matrix.mul_assoc]
  rw [show (Hᴴᵀ)ᴴ = Hᵀ by ext; simp]

theorem amp_pair (A H : Op ι) (B G : Op κ) :
    amp H A ⊗ₖ amp G B = amp (H ⊗ₖ G) (A ⊗ₖ B) := by
  rw [amp,amp,amp,conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul]

theorem link_halves (A : Op (υ × τ)) (B : Op (υ × κ)) (H : Op τ) (G : Op κ) :
    link (amp ((1:Op υ) ⊗ₖ H) A) (amp ((1:Op υ) ⊗ₖ G) B) =
      amp (G ⊗ₖ Hᴴᵀ) (link A B) := by
  rw [link_blocks,link_blocks]
  simp only [subBlock_amp,trans_amp,amp_pair]
  simp only [amp,Matrix.mul_sum,Matrix.sum_mul]

def pairedBlocks (A : Op (ι × κ)) (B : Op (υ × τ)) : Op ((ι × υ) × (κ × τ)) :=
  Matrix.of fun i j => A (i.1.1,i.2.1) (j.1.1,j.2.1) * B (i.1.2,i.2.2) (j.1.2,j.2.2)

theorem paired_pos {A : Op (ι × κ)} {B : Op (υ × τ)} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    0 ≤ pairedBlocks A B :=
  ((ha.posSemidef.kronecker hb.posSemidef).submatrix
    (fun i : (ι × υ) × (κ × τ) => ((i.1.1,i.2.1),(i.1.2,i.2.2)))).nonneg

theorem link_pair (A : Op (ι × ρ)) (A' : Op (υ × μ)) (B : Op (ι × κ)) (B' : Op (υ × τ)) :
    link (pairedBlocks A A') (pairedBlocks B B') = pairedBlocks (link A B) (link A' B') := by
  ext ⟨⟨i,j⟩,⟨a,b⟩⟩ ⟨⟨l,m⟩,⟨c,f⟩⟩
  simp only [link,of_apply,pairedBlocks,Fintype.sum_prod_type,Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ =>
    Finset.sum_congr rfl fun x _ => ?_
  ring

theorem link_separated (A : Op (ι × ρ)) (A' : Op (υ × μ)) (B : Op (ι × κ)) (B' : Op (υ × τ))
    (H : Op (ρ × μ)) (G : Op (κ × τ)) :
    link (amp ((1:Op (ι × υ)) ⊗ₖ H) (pairedBlocks A A'))
      (amp ((1:Op (ι × υ)) ⊗ₖ G) (pairedBlocks B B')) =
    amp (G ⊗ₖ Hᴴᵀ) (pairedBlocks (link A B) (link A' B')) := by
  rw [link_halves,link_pair]


end TwoD.B
