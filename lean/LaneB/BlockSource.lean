import LaneB.FlagTable
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

theorem combined_pos {I : Type} [DecidableEq I] {X : I → Alg d} {s : I → Finset S}
    (hs : ∀ i j, i ≠ j → Disjoint (s i) (s j))
    (hx : ∀ i, Supported d (s i) (X i)) (hp : ∀ i, (X i).PosSemidef) (l : List I) :
    (l.map X).prod.PosSemidef ∧ Supported d (l.toFinset.biUnion s) (l.map X).prod := by
  induction l with
  | nil =>
    simp only [List.map_nil,List.prod_nil]
    exact ⟨Matrix.PosSemidef.one,⟨1,(embed_identity _ _).symm⟩⟩
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,List.toFinset_cons,Finset.biUnion_insert]
    have hc : Commute (X i) (l.map X).prod := by
      apply Commute.list_prod_right
      intro Y hy
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
      by_cases h : i = j
      · rw [h];exact Commute.refl _
      · exact (supported_prod _ _ _ _ (hx i) (hx j)).2 (hs i j h)
    exact ⟨(hc.mul_nonneg (hp i).nonneg ih.1.nonneg).posSemidef,
      (supported_prod _ _ _ _ (hx i) ih.2).1⟩

theorem chosen_block (g : Mesh L n h) (f : TwoD.J.Frame e n) (I : Finset (Torus n))
    (b : Bool) :
    chosen b (holes g I) (I.biUnion (patchSites g f)) ⊆
      I.biUnion (outputSites g f) := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp hx
  by_cases he : x ∈ holes g I
  · obtain ⟨j,hj,hxj⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨j,hj,Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxj⟩)⟩
  · have hr : x ∈ f.ringSet i := (Finset.mem_union.mp h).resolve_left
      (fun h' => he (Finset.mem_biUnion.mpr ⟨i,hi,h'⟩))
    exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [route,he,hr]⟩)⟩

theorem padded_positive {A : Alg e} (ha : A.PosSemidef) (b : Bool) (s : Finset (Torus L)) :
    (padded b s A).PosSemidef := by
  rw [padded,drawn_mat]
  exact ((ha.kronecker Matrix.PosSemidef.one).submatrix _).smul (by positivity)

theorem block_source {W : Alg e} {C : ℝ} (he : Exterior g W f C) (hn : 100 ∣ n) (a : GroupIdx n) :
    let T := sourceBlock f hn a
    T.PosSemidef ∧ ∀ b, Supported (doubled e) (blockSites g f hn a) (padded b (region g hn a) T) := by
  have h := combined_pos he.separate he.locality he.positive (members hn a)
  exact ⟨h.1,fun b => supported_mono (chosen_block g f (members hn a).toFinset b) (padded_support h.2 _ _)⟩


end TwoD.B
