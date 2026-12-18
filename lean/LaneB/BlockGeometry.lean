import LaneB.Members
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
attribute [local irreducible] TwoD.J.members
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

theorem out_patch {i : Torus n} {x : Slots L}
    (hx : x ∈ outputSites g f i) : x.2 ∈ patchSites g f i := by
  rcases Finset.mem_union.mp hx with h|h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mp h).2
  · exact Finset.mem_union_right _ (Finset.mem_filter.mp h).2.2

theorem disjoint_blocks {W : Alg e} {C : ℝ} (he : Exterior g W f C)
    (hn : 100 ∣ n) (a b : GroupIdx n) (hab : a ≠ b) :
    Disjoint (blockSites g f hn a) (blockSites g f hn b) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,hix⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨j,hj,hjx⟩ := Finset.mem_biUnion.mp hy
  have hij : i ≠ j := by
    rintro rfl
    exact member_distinct hab (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj)
  exact Finset.disjoint_left.mp (he.separate _ _ hij) (out_patch hix) (out_patch hjx)

theorem layers_block (g : Mesh L n h) (f : TwoD.J.Frame e n) (hn : 100 ∣ n) (a : GroupIdx n) :
    layers (region g hn a) ⊆ blockSites g f hn a := by
  intro x hx
  obtain ⟨i,hi,hix⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hx).2
  exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_union_left _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hix⟩)⟩

theorem region_all (g : Mesh L n h) (hn : 100 ∣ n) (a : GroupIdx n) :
    region g hn a ⊆ interiors g := by
  intro x hx
  obtain ⟨i,_,hix⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hix⟩

theorem block_shape {W : Alg e} {C : ℝ} (he : Exterior g W f C)
    (hn : 100 ∣ n) (a : GroupIdx n) :
    blockSites g f hn a ⊆ layers (region g hn a) ∪ original (region g hn a)ᶜ := by
  intro x hx
  obtain ⟨i,hi,hix⟩ := Finset.mem_biUnion.mp hx
  rcases Finset.mem_union.mp hix with hu|hu
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨i,hi,(Finset.mem_filter.mp hu).2⟩⟩)
  · obtain ⟨h1,h2⟩ := (Finset.mem_filter.mp hu).2
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h1,
      Finset.mem_compl.mpr fun hg => Finset.mem_compl.mp (he.margin i h2) (region_all g hn a hg)⟩)

theorem move_region (g : Mesh L n h) (hn : 100 ∣ n) (p : Finset (GroupIdx n)) (a : GroupIdx n) :
    moved g hn (insert a p) = moved g hn p ∪ region g hn a := by
  unfold moved covered region holes
  rw [Finset.biUnion_insert,Finset.union_biUnion,Finset.union_comm]

theorem move_separate {W : Alg e} {C : ℝ} (he : Exterior g W f C) (hn : 100 ∣ n)
    {p : Finset (GroupIdx n)} {a : GroupIdx n} (ha : a ∉ p) :
    Disjoint (region g hn a) (moved g hn p) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi,hix⟩ := Finset.mem_biUnion.mp hy
  obtain ⟨b,hb,hbi⟩ := Finset.mem_biUnion.mp hi
  have hx' : (false,x) ∈ layers (region g hn a) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
  have hy' : (false,x) ∈ layers (region g hn b) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨i,hbi,hix⟩⟩
  exact Finset.disjoint_left.mp (disjoint_blocks he hn a b (fun h => ha (h.symm ▸ hb)))
    (layers_block g f hn a hx') (layers_block g f hn b hy')


end TwoD.B
