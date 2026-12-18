import LaneB.TwinRoot
import LaneA.Weight
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype α] [DecidableEq α]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 500000

/-- A Hilbert–Schmidt slice. The equivalence selects both indices of one factor. -/
def compress (e : ι × κ ≃ α) (g : Op ι) (X : Op α) : Op κ :=
  Matrix.of fun a b => trace (gᴴ * Matrix.of fun i j => X (e (i,a)) (e (j,b)))

theorem compress_hs (e : ι × κ ≃ α) {g : Op ι} (hg : hs g = 1) (X : Op α) :
    hs (compress e g X) ≤ hs X := by
  apply le_of_sq_le_sq _ (hs_nn _)
  rw [hs_sq,hs_entries,hs_sq,hs_entries,← Equiv.sum_comp e]
  simp_rw [← Equiv.sum_comp e (fun i => ‖X i _‖^2)]
  simp only [Fintype.sum_prod_type]
  rw [Finset.sum_comm (f := fun j b => ∑ i, ∑ a, ‖X (e (i,a)) (e (j,b))‖^2)]
  refine Finset.sum_le_sum fun b _ => ?_
  simp_rw [Finset.sum_comm (f := fun i a => ‖X (e (i,a)) (e (_,b))‖^2)]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  let Y := Matrix.of fun i j => X (e (i,a)) (e (j,b))
  have h := trace_cs g Y
  rw [hg,one_mul] at h
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq
  rw [hs_sq,hs_entries]
  rfl

def flipCopy (p : (ι × κ) × ι) : (ι × κ) × ι := ((p.2,p.1.2),p.1.1)

def patchSwap (ι κ : Type) [DecidableEq ι] [DecidableEq κ] : Op ((ι × κ) × ι) :=
  Matrix.of fun x y => if flipCopy x = y then 1 else 0

theorem flip_iff (x y : (ι × κ) × ι) : flipCopy x = y ↔ x = flipCopy y := by
  constructor <;> intro h <;> subst_vars <;> rfl

theorem swap_left (X : Op ((ι × κ) × ι)) (x y) :
    (patchSwap ι κ * X) x y = X (flipCopy x) y := by
  simp [Matrix.mul_apply,patchSwap]

theorem swap_right (X : Op ((ι × κ) × ι)) (x y) :
    (X * patchSwap ι κ) x y = X x (flipCopy y) := by
  simp [Matrix.mul_apply,patchSwap,flip_iff _ y]

theorem swap_square : patchSwap ι κ * patchSwap ι κ = 1 := by
  ext x y
  rw [swap_left,patchSwap,of_apply,one_apply]
  rfl

theorem swap_unitary : patchSwap ι κ ∈ Matrix.unitaryGroup ((ι × κ) × ι) ℂ := by
  have he : (patchSwap ι κ)ᴴ = patchSwap ι κ := by
    ext x y
    simp only [conjTranspose_apply,patchSwap,of_apply,flip_iff y x]
    by_cases h : y = flipCopy x <;> simp [h,Ne.symm]
  change (patchSwap ι κ)ᴴ * patchSwap ι κ = 1 ∧ patchSwap ι κ * (patchSwap ι κ)ᴴ = 1
  rw [he,swap_square]
  exact ⟨rfl,rfl⟩

theorem compress_diff (D : Op (ι × κ)) {g : Op ι} (ht : trace (gᴴ*g) = 1) :
    let S := patchSwap ι κ
    compress (Equiv.prodComm ι (ι × κ)) g (S * (D ⊗ₖ g) * S - D ⊗ₖ g) =
        g ⊗ₖ compress (Equiv.refl _) g D - D := by
  intro S
  ext a b
  let R := Matrix.of fun i j => D (i,a.2) (j,b.2)
  have he : (Matrix.of fun i j => (S * (D ⊗ₖ g) * S - D ⊗ₖ g) (a,i) (b,j)) =
      g a.1 b.1 • R - D a b • g := by
    ext i j
    simp only [of_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,S,swap_right,swap_left,
      kroneckerMap_apply,flipCopy,R]
    ring
  change trace (gᴴ * Matrix.of fun i j => (S * (D ⊗ₖ g) * S - D ⊗ₖ g) (a,i) (b,j)) =
    g a.1 b.1 * trace (gᴴ * R) - D a b
  rw [he,mul_sub,mul_smul_comm,mul_smul_comm,trace_sub,trace_smul,trace_smul,ht,smul_eq_mul,
    smul_eq_mul,mul_one]

theorem patch_contraction (D : Op (ι × κ)) {g : Op ι} (ht : trace (gᴴ*g) = 1) :
    ∃ Z : Op κ, hs Z ≤ hs D ∧
      hs (D - g ⊗ₖ Z) ≤ hs (bracket (patchSwap ι κ) (D ⊗ₖ g)) := by
  have hg : hs g = 1 := by simp [hs,hsSq,ht]
  refine ⟨_,compress_hs (Equiv.refl _) hg D,?_⟩
  let S := patchSwap ι κ
  have h := compress_hs (Equiv.prodComm ι (ι × κ)) hg (S * (D ⊗ₖ g) * S - D ⊗ₖ g)
  rw [compress_diff D ht] at h
  rw [← vecHS_norm,map_sub,norm_sub_rev,← map_sub,vecHS_norm]
  apply h.trans
  have he : S * (D ⊗ₖ g) * S - D ⊗ₖ g = bracket S (D ⊗ₖ g) * S := by
    rw [bracket,sub_mul,mul_assoc (D ⊗ₖ g),swap_square,mul_one]
  rw [he]
  exact (hs_unitary_right ⟨S,swap_unitary⟩ _).le

end TwoD.D
