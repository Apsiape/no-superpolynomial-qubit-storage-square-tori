import LaneB.BlockGeometry
import LaneB.Reroute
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

def access (s t : Finset (Torus L)) (b : Bool) := (layers s)ᶜ ∪ chosen b s t

theorem outside_access {s : Finset (Torus L)} {u : Finset (Slots L)}
    (h : u ⊆ layers s ∪ original sᶜ) : u ∩ (layers s)ᶜ ⊆ chosen false s sᶜ := by
  intro x hx
  have hx' := Finset.mem_inter.mp hx
  have ho := (Finset.mem_union.mp (h hx'.1)).resolve_left (Finset.mem_compl.mp hx'.2)
  have h1 := (Finset.mem_filter.mp ho).2
  exact chosen_iff.mpr ⟨h1.2,Prod.ext (by simp [route,h1.1]) rfl⟩

theorem side_access {s t : Finset (Torus L)} {u : Finset (Slots L)} {b : Bool}
    (h : u ⊆ layers s ∪ original sᶜ) (ht : sᶜ ⊆ t) :
    u ∩ access s t b ⊆ chosen b s t := by
  intro x hx
  obtain ⟨hx,hx'⟩ := Finset.mem_inter.mp hx
  rcases Finset.mem_union.mp hx' with hy|hy
  · obtain ⟨h1,h2⟩ := chosen_iff.mp (outside_access h (Finset.mem_inter.mpr ⟨hx,hy⟩))
    exact chosen_iff.mpr ⟨ht h1,h2.trans (by simp [route,Finset.mem_compl.mp h1])⟩
  · exact hy

theorem all_losses {a : GroupIdx n} (i : RecIdx) :
    lostGroup hn a i ⊆ (members hn a).toFinset := by
  cases i with
  | none => exact Finset.Subset.refl _
  | some j => exact single_inside _ _ _

theorem side_avail (g : Mesh L n h) (hn : 100 ∣ n) (p : Finset (GroupIdx n)) (a : GroupIdx n)
    (b : Bool) (r : RecordVec n) :
    avail g hn b (insert a p) (patternAt hn (insert a p) r) ⊆
      access (region g hn a) (retained g b (region g hn a) (lostGroup hn a (r a))) b := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  by_cases he : y ∈ region g hn a
  · apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨y,Finset.mem_compl.mpr ?_,by simp [route,move_region,he]⟩
    intro h'
    apply Finset.mem_compl.mp hy
    rcases Finset.mem_union.mp h' with h'|h'
    · exact Finset.mem_union_left _ (Finset.mem_inter.mp h').1
    · obtain ⟨i,hi,hiy⟩ := Finset.mem_biUnion.mp h'
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,
        Finset.mem_biUnion.mpr ⟨a,Finset.mem_insert_self _ _,hi⟩,hiy⟩)
  · exact Finset.mem_union_left _ (Finset.mem_compl.mpr fun h => he (Finset.mem_filter.mp h).2)

theorem external_draw {A : Alg e} {s : Finset (Torus L)} (ha : Supported e sᶜ A) :
    Supported (doubled e) (layers s)ᶜ (drawn e false ∅ A) := by
  apply supported_mono _ (drawn_support ha false ∅)
  intro x hx
  exact Finset.mem_compl.mpr fun h =>
    Finset.mem_compl.mp (chosen_iff.mp hx).1 (Finset.mem_filter.mp h).2


end TwoD.B
