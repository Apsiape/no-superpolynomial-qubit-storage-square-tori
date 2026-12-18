import LaneB.Physical
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L h r k : ℕ} {e : Sites (Torus L)} {Z : Finset (Torus L)}
  {v : TwoD.J.Visible} {a : Axes (Torus L)} {m : BandModel e Z v}
  {H : ℝ} {o : Torus L}

def flipExit (X : Op ((ι × S) × κ)) :=
  X.submatrix (switchEnd ι κ S) (switchEnd ι κ S)

theorem flip_mul (X Y : Op ((ι × S) × κ)) : flipExit (X*Y) = flipExit X * flipExit Y := by
  unfold flipExit
  rw [Matrix.submatrix_mul_equiv]

theorem flip_injective : Function.Injective (flipExit (ι := ι) (κ := κ) (S := S)) := by
  intro X Y h
  exact congrArg (flipExit (ι := ι) (κ := S) (S := κ)) h

theorem flip_sides (A : Op S) :
    flipExit (bothSides ι κ A) = external (ι × κ) A := by
  ext ⟨⟨a,b⟩,x⟩ ⟨⟨c,d⟩,y⟩
  change (1 : Op ι) a c * A x y * (1 : Op κ) b d =
    (1 : Op (ι × κ)) (a,b) (c,d) * A x y
  by_cases h : a = c <;> simp [Matrix.one_apply,ite_mul,mul_ite,h]

theorem flip_block (m : BandModel e Z v) (D : VisibleOp v) (i j : Fin v.j × Fin v.y) :
    subBlock (flipExit (fullWeight m D)) i j =
      TwoD.J.onSheet m (subBlock (flipExit D) i j) := by
  let u := wholeSpace m
  suffices hh : (subBlock (flipExit (fullWeight m D)) i j).submatrix u u =
      (TwoD.J.onSheet m (subBlock (flipExit D) i j)).submatrix u u by
    ext x y
    simpa only [Matrix.submatrix_apply,Equiv.apply_symm_apply] using congrArg
      (fun A => A (u.symm x) (u.symm y)) hh
  dsimp only [u]
  rw [whole_sheet]
  ext ⟨x,p⟩ ⟨y,q⟩
  change (thicken (Piece e Zᶜ) D)
    ((i.1,(wholeSpace m).symm (wholeSpace m (x,p))),i.2)
    ((j.1,(wholeSpace m).symm (wholeSpace m (y,q))),j.2) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rfl

theorem weight_outside (m : BandModel e Z v) (D : VisibleOp v) {U : Alg e}
    (hs : Supported e Zᶜ U) :
    Commute (bothSides (Fin v.j) (Fin v.y) U) (fullWeight m D) := by
  show _ * _ = _ * _
  apply flip_injective
  rw [flip_mul,flip_mul,flip_sides]
  refine ((front_comm _ _).mpr ?_).eq
  intro i j
  rw [flip_block]
  exact (supported_prod _ _ _ _ hs (show Supported e Z _ from ⟨_,rfl⟩)).2 disjoint_compl_left

theorem free_weight (m : BandModel e Z v) {D : VisibleOp v}
    {X : ExtendedOp e v} (hu : IsUnit X) (hg : X*Xᴴ = fullWeight m D) :
    Admissible (d := e) (bothSides (Fin v.j) (Fin v.y)) X Zᶜ 1 := by
  intro U hU hs
  have hc := weight_outside m D hs
  rw [← hg] at hc
  have ht := visible_unit (visible_sides e (Fin v.j) (Fin v.y)) hU
  rw [similarity_apply,mul_assoc]
  apply relative_norm hu zero_le_one
  rw [conjTranspose_mul,mul_assoc,← mul_assoc X Xᴴ,← mul_assoc,hc.eq,mul_assoc,
    show bothSides (Fin v.j) (Fin v.y) U * (bothSides (Fin v.j) (Fin v.y) U)ᴴ = 1 from ht.2,
    mul_one,one_pow,one_smul]

theorem band_active {n : ℕ} {g : Mesh L n h} {f : TwoD.J.Frame e n}
    (i : Torus n) (b : Bool) (r k : ℕ) :
    bandSites g f i b r k ⊆ (chart g f i).active := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx|hx <;>
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).1).1

theorem full_weight_bound {D : VisibleOp v} (ht : jointTests a H m) (hd : fourChoices m D)
    (hz : Z ⊆ a.active)
    {X : ExtendedOp e v} (hu : IsUnit X) (hg : X*Xᴴ = fullWeight m D)
    (x : Torus L) (j : ℕ) {U : Alg e} (hs : Supported e (ballOn {x} j) U) :
    ‖similarity X (bothSides (Fin v.j) (Fin v.y) U)‖ ≤ Real.exp (2*H*((j:ℝ)+1))*‖U‖ := by
  have hsub : ballOn {x} j ⊆ atSite a x j ∩ Z ∪ Zᶜ := by
    intro y hy
    by_cases h : y ∈ Z
    · have hxy : torusDist x y ≤ j := by simpa [ballOn] using hy
      exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hz h,hxy⟩,h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_compl.mpr h)
  have hπ := visible_sides e (Fin v.j) (Fin v.y)
  have hc := cover_add hπ hu (cover_single (weight_bound ht hd hu hg x j))
    (free_weight m hu hg)
  rw [mul_one] at hc
  have hi := region_operator hπ hu (Real.exp_pos _) hc (supported_mono hsub hs)
  rw [pow_two,← Real.exp_add,← two_mul,← mul_assoc] at hi
  exact hi


end TwoD.B
