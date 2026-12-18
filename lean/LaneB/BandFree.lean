import LaneB.PadGram
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {σ τ υ ρ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    [Fintype υ] [DecidableEq υ] [Fintype ρ] [DecidableEq ρ]

theorem front_block_l (A : Op ι) (P : Op (τ × ι)) (i j : τ) :
    subBlock (external τ A * P) i j = A * subBlock P i j := by
  change subBlock (((1 : Op τ) ⊗ₖ A) * P) i j = _
  ext x y
  simp [subBlock,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]

theorem front_block_r (A : Op ι) (P : Op (τ × ι)) (i j : τ) :
    subBlock (P * external τ A) i j = subBlock P i j * A := by
  change subBlock (P * ((1 : Op τ) ⊗ₖ A)) i j = _
  ext x y
  simp [subBlock,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply,ite_mul,mul_ite]

theorem front_comm (A : Op ι) (P : Op (τ × ι)) :
    Commute (external τ A) P ↔ ∀ i j : τ, Commute A (subBlock P i j) := by
  constructor
  · intro hc i j
    show A * _ = _ * A
    rw [← front_block_l,← front_block_r,hc.eq]
  · intro hc
    show _ * _ = _ * _
    ext ⟨i,x⟩ ⟨j,y⟩
    have h := (hc i j).eq
    rw [← front_block_l,← front_block_r] at h
    exact congrArg (fun B : Op ι => B x y) h

theorem undo_lift_comm [Nonempty κ] {A B : Op ι}
    (h : Commute (liftR κ A) (liftR κ B)) : Commute A B := by
  have he := h.eq
  rw [← lift_mul,← lift_mul] at he
  obtain ⟨k⟩ := ‹Nonempty κ›
  show A*B = B*A
  ext i j
  simpa [liftR] using congrArg (fun M : Op (ι × κ) => M (i,k) (j,k)) he

open TwoD.J
variable {L h r k : ℕ} {e : Sites (Torus L)} {Z : Finset (Torus L)}
  {v : TwoD.J.Visible} {a : Axes (Torus L)} {m : BandModel e Z v}
  {H : ℝ} {o : Torus L}

theorem sheet_comm (m : BandModel e Z v) {A B : Op (Fin v.z)} (hc : Commute A B) :
    Commute (TwoD.J.onSheet m A) (TwoD.J.onSheet m B) := by
  have hA : Supported e Z (TwoD.J.onSheet m A) := ⟨_,rfl⟩
  have hB : Supported e Z (TwoD.J.onSheet m B) := ⟨_,rfl⟩
  show _ * _ = _ * _
  rw [← sheet_read m (support_pair hA hB),← sheet_read m (support_pair hB hA),
      read_mul m hA hB,read_mul m hB hA,read_sheet,read_sheet,hc.eq]

theorem left_slice (m : BandModel e Z v) (i j : Fin v.j) :
    subBlock (bandP m) i j = TwoD.J.onSheet m (subBlock (fromLeft m) i j) := by
  let u := wholeSpace m
  suffices hh : (subBlock (bandP m) i j).submatrix u u =
      (TwoD.J.onSheet m (subBlock (fromLeft m) i j)).submatrix u u by
    ext x y
    simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using congrArg
      (fun A => A (u.symm x) (u.symm y)) hh
  dsimp only [u]
  rw [whole_sheet]
  ext ⟨x,p⟩ ⟨y,q⟩
  change (frontMore (Piece e Zᶜ) (fromLeft m))
    (i,(wholeSpace m).symm (wholeSpace m (x,p))) (j,(wholeSpace m).symm (wholeSpace m (y,q))) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

theorem bandP_free (hf : BandForm a o h r k H m) {X : Alg e}
    (hx : Supported e (sideCollar a r k false)ᶜ X) :
    Commute (external (Fin v.j) X) (bandP m) := by
  let _ : Nonempty (Fin v.y) := ⟨⟨0,hf.inhabited.2.2⟩⟩
  refine commute_from_sites (visible_external e _) ?_ hx
  intro x h a₁ a₂
  have hu := unit_supported (d := e) x a₁ a₂
  rw [front_comm]
  intro i j
  rw [left_slice]
  by_cases hz : x ∈ Z
  · have ht := supported_mono (Finset.singleton_subset_iff.mpr hz) hu
    have hc := hf.left.2 (bandRead m (unitAt e x a₁ a₂))
      (by rw [sheet_read m ht]; exact supported_mono (Finset.singleton_subset_iff.mpr h) hu)
    have hd : Commute (CFC.sqrt (Dl m)) (legZ v (bandRead m (unitAt e x a₁ a₂))) :=
      hc.cfcₙ_nnreal NNReal.sqrt
    rw [(ends_sqrt hf).1,leg_external] at hd
    have hg := (front_comm _ _).mp (undo_lift_comm hd).symm i j
    simpa only [sheet_read m ht] using sheet_comm m hg
  · have ho : Supported e Z (TwoD.J.onSheet m (subBlock (fromLeft m) i j)) := ⟨_,rfl⟩
    exact (supported_prod _ _ _ _ hu ho).2 (Finset.disjoint_singleton_left.mpr hz)


end TwoD.B
