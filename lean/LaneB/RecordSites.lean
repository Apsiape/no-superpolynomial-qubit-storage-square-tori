import LaneB.PayLoss
import LaneB.BlockGeometry
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

variable {s : Finset (Torus L)} {W : Alg e} {C : ℝ}

def viewSites (g : Mesh L n h) (s : Finset (Torus L)) (b : Bool) :=
  chosen b s (retained g b s ∅)

theorem view_iff {x : Slots L} {b : Bool} :
    x ∈ viewSites g s b ↔ (x.2 ∈ s → x.2 ∉ tape g b) ∧ x = route b s x.2 := by
  rw [viewSites,chosen_iff]
  simp [retained,holes]
  tauto

theorem common_sites (g : Mesh L n h) (s : Finset (Torus L)) (b : Bool) :
    viewSites g s (!b) ∩ viewSites g s b = chosen false s sᶜ := by
  ext x
  rw [Finset.mem_inter,view_iff,view_iff,chosen_iff]
  by_cases hx : x.2 ∈ s
  · cases b <;> simp [hx,route] <;> grind
  · simp [hx,route]

theorem view_no_loss {b : Bool} {l : Finset (Torus n)} :
    chosen b s (retained g b s l) ⊆ viewSites g s b := by
  intro x hx
  obtain ⟨h1,h2⟩ := chosen_iff.mp hx
  exact view_iff.mpr ⟨fun h h' => Finset.mem_compl.mp h1
    (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h',h⟩)),h2⟩

theorem local_region (he : Exterior g W f C) {I : Finset (Torus n)} {i : Torus n}
    (hi : i ∈ I) {x : Torus L} (hx : x ∈ patchSites g f i) :
    x ∈ holes g I ↔ x ∈ vertex g i := by
  refine ⟨?_,fun h => Finset.mem_biUnion.mpr ⟨i,hi,h⟩⟩
  intro h
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp h
  by_cases hij : i = j
  · rwa [hij]
  exact (Finset.disjoint_left.mp (he.separate _ _ hij) hx (Finset.mem_union_left _ hj)).elim

theorem view_local (he : Exterior g W f C) {I : Finset (Torus n)} {i : Torus n}
    (hi : i ∈ I) (b : Bool) {A : Alg (doubled e)} (hs : Supported (doubled e) (outputSites g f i) A) :
    keep (doubled e) (viewSites g (holes g I) b) A = keep (doubled e) (viewSites g (vertex g i) b) A := by
  apply keep_trim hs
  ext x
  rw [Finset.mem_inter,Finset.mem_inter]
  by_cases h : x ∈ outputSites g f i
  · simp only [view_iff,route,local_region he hi (out_patch h)]
  · simp [h]

theorem chosen_local (g : Mesh L n h) (f : TwoD.J.Frame e n) (i : Torus n) (b : Bool) :
    chosen b (vertex g i) (patchSites g f i) ⊆ outputSites g f i := by
  simpa [holes] using chosen_block g f {i} b

theorem loss_subset (hE : Exterior g W f C) {b : Bool} {l I : Finset (Torus n)} {i : Torus n}
    (hi : i ∈ I) (hl : i ∈ l) :
    outputSites g f i ∩ chosen b (holes g I) (retained g b (holes g I) l) ⊆
      viewSites g (holes g I) (!b) := by
  intro x hx
  obtain ⟨h1,h2⟩ := Finset.mem_inter.mp hx
  have h3 := chosen_iff.mp h2
  have hn : x.2 ∉ vertex g i := fun h => Finset.mem_compl.mp h3.1
    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hl,h⟩))
  have he := show x.2 ∉ holes g I from fun h => hn ((local_region hE hi (out_patch h1)).mp h)
  exact view_iff.mpr ⟨fun h => (he h).elim,h3.2.trans (by simp [route,he])⟩


end TwoD.B
