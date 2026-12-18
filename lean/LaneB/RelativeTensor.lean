import LaneB.ChannelBand
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


def RelErr (r : ℝ) (T A B : Op ι) := A ≤ B + r • T ∧ B ≤ A + r • T

theorem rel_close {r : ℝ} {T A : Op ι} : RelErr r T A T ↔ Close r A T := by
  rw [RelErr,Close,psd_iff,psd_iff,sub_smul,add_smul,one_smul,sub_le_iff_le_add,and_comm]

theorem rel_weaken {r s : ℝ} {T A B : Op ι} (ht : 0 ≤ T) (hrs : r ≤ s)
    (h : RelErr r T A B) : RelErr s T A B :=
  ⟨h.1.trans (add_le_add le_rfl (smul_le_smul_of_nonneg_right hrs ht)),
    h.2.trans (add_le_add le_rfl (smul_le_smul_of_nonneg_right hrs ht))⟩

theorem rel_triangle {r s : ℝ} {T A B C : Op ι}
    (h : RelErr r T A B) (k : RelErr s T B C) : RelErr (r+s) T A C := by
  rw [RelErr,add_smul]
  constructor
  · apply (h.1.trans (add_le_add k.1 le_rfl)).trans_eq
    abel
  · apply (k.2.trans (add_le_add h.2 le_rfl)).trans_eq
    abel

theorem kron_mono_left {A B : Op ι} {T : Op κ} (h : A ≤ B) (ht : 0 ≤ T) :
    A ⊗ₖ T ≤ B ⊗ₖ T := by
  rw [Matrix.le_iff] at h ⊢
  have he : B ⊗ₖ T - A ⊗ₖ T = (B-A) ⊗ₖ T := by ext; simp [sub_mul]
  rw [he]
  exact h.kronecker ht.posSemidef

theorem kron_mono_right {A B : Op ι} {T : Op κ} (ht : 0 ≤ T) (h : A ≤ B) :
    T ⊗ₖ A ≤ T ⊗ₖ B := by
  rw [Matrix.le_iff] at h ⊢
  have he : T ⊗ₖ B - T ⊗ₖ A = T ⊗ₖ (B-A) := by ext; simp [mul_sub]
  rw [he]
  exact ht.posSemidef.kronecker h

theorem rel_tensor_left {r b : ℝ} {A B T : Op ι} {X U : Op κ} (hr : 0 ≤ r)
    (ht : 0 ≤ T) (h : RelErr r T A B) (hx : 0 ≤ X) (hX : X ≤ b • U) :
    RelErr (r*b) (T ⊗ₖ U) (A ⊗ₖ X) (B ⊗ₖ X) := by
  have h1 := kron_mono_left h.1 hx
  have h2 := kron_mono_left h.2 hx
  have h3 := kron_mono_right (smul_nonneg hr ht) hX
  rw [kronecker_smul,smul_kronecker,smul_kronecker,smul_smul,mul_comm b] at h3
  rw [add_kronecker,smul_kronecker] at h1 h2
  exact ⟨h1.trans (add_le_add le_rfl h3),h2.trans (add_le_add le_rfl h3)⟩

theorem rel_tensor_right {r b : ℝ} {A B T : Op ι} {X U : Op κ} (hr : 0 ≤ r)
    (ht : 0 ≤ T) (h : RelErr r T A B) (hx : 0 ≤ X) (hX : X ≤ b • U) :
    RelErr (b*r) (U ⊗ₖ T) (X ⊗ₖ A) (X ⊗ₖ B) := by
  have h1 := kron_mono_right hx h.1
  have h2 := kron_mono_right hx h.2
  have h3 := kron_mono_left hX (smul_nonneg hr ht)
  rw [smul_kronecker,kronecker_smul,kronecker_smul,smul_smul] at h3
  rw [kronecker_add,kronecker_smul] at h1 h2
  exact ⟨h1.trans (add_le_add le_rfl h3),h2.trans (add_le_add le_rfl h3)⟩


end TwoD.B
