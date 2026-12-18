import LaneD.IdleExterior
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.B TwoD.X
open TwoD.J (Mesh vertex volume)
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z : ℕ} {r J β C q y : ℝ}

def polarMask (g : Mesh L n h) (F : Interaction e) (i : Torus n) :=
  keepMask F (vertex g i) (stays g i)

def edgeMask (g : Mesh L n h) (F : Interaction e) (i : Torus n) :=
  keepMask F (vertex g i) (confinedTerm (vertex g i))

theorem polar_base (g : Mesh L n h) (F : Interaction e) (β : ℝ) (i : Torus n) :
    cutBase β F (polarMask g F i) =
      (sectors g e (scaled F β)).K i + outBase (scaled F β) (vertex g i) :=
  mask_parts _ _ _ (p := stays g i) fun _ => stays_in

theorem edge_base (g : Mesh L n h) (F : Interaction e) (β : ℝ) (i : Torus n) :
    cutBase β F (edgeMask g F i) = rimBase g (scaled F β) i := by
  rw [rimBase,rimTerm,energy_out]
  exact mask_parts _ _ _ (p := confinedTerm (vertex g i)) fun _ => id

theorem polar_cuts (g : Mesh L n h) (F : Interaction e) (β : ℝ) (i : Torus n) :
    let D := scaled F β
    let b := sectors g e D
    let a := polarMask g F i
    let c := edgeMask g F i
    cutU β F a c = angularU g D b i ∧ cutF β F a c = angularF g D b i := by
  intro D b a c
  have he : restored β F a c = angularV g D b i := by
    rw [restored,show cutBase β F c = _ from edge_base g F β i,rimBase,rimTerm,energy_out,
      show cutBase β F a = _ from polar_base g F β i,add_sub_add_right_eq_sub]
    rfl
  rw [cutF_restore,cutU,he,show cutBase β F a = _ from polar_base g F β i]
  exact idle_flows (b.herm i) (part_herm D _) (angular_herm g D b i) (b.supp i)
    (sup_sub (inside_local D _) (b.supp i)) (out_base_local D _)

theorem edge_cuts (g : Mesh L n h) (F : Interaction e) (β : ℝ) (i : Torus n) :
    let D := scaled F β
    let c := edgeMask g F i
    cutU β F c (allIn F) = spin (rimBase g D i) (rimTerm g D i) ∧
    cutF β F c (allIn F) = restore (rimBase g D i) (rimTerm g D i) := by
  dsimp only
  have he : restored β F (edgeMask g F i) (allIn F) = rimTerm g (scaled F β) i := by
    rw [restored,allIn_base,← scaled_energy,edge_base,rimBase,sub_sub_cancel]
  rw [cutF_restore,cutU,he,edge_base]
  exact ⟨rfl,rfl⟩

def pullSet (g : Mesh L n h) (F : Interaction e) (i : Torus n) :=
  Finset.univ.filter (angularList g F i) ∪
    Finset.univ.filter (fun j => X.crosses (vertex g i) (F.supp j))

theorem pull_cuts (g : Mesh L n h) (F : Interaction e) (i : Torus n) :
    CutSet F (pullSet g F i) (polarMask g F i) (edgeMask g F i) := by
  intro j hj
  have hc : ¬X.crosses (vertex g i) (F.supp j) :=
    fun hx => hj (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩))
  have ha : ¬angularList g F i j :=
    fun hx => hj (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩))
  by_cases hm : X.meets (vertex g i) (F.supp j)
  · obtain ⟨x,hx,_⟩ := id hm
    have hi : confinedTerm (vertex g i) (F.supp j) := ⟨⟨x,hx⟩,Classical.byContradiction fun h => hc ⟨hm,h⟩⟩
    have hs : stays g i (F.supp j) := Classical.byContradiction fun h => ha ⟨hi,h⟩
    simp [polarMask,edgeMask,keepMask,hi,hs]
  · simp [polarMask,edgeMask,keepMask,hm]

end TwoD.D
