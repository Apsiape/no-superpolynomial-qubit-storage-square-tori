import LaneJ.Patterns

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {L n h : ℕ} {g : Mesh L n h} {hn : 100 ∣ n} {d : Sites (Torus L)}
set_option maxHeartbeats 800000

theorem near_border (u : Lines L n h) {i : Fin n} {x : Fin L} (hx : here u i x)
    (hi : ¬inside u i x) : ∃ j, axisPatch (u.pt j) (80*h) x := by
  by_cases he : x.val < (u.pt i).val + 40*h
  · refine ⟨i, Or.inl ?_⟩
    have := hx.1; rw [forward, ite_eq_left hx.1]; omega
  have ha : u.stop i ≤ x.val + 40*h := by unfold inside at hi; omega
  have hb := hx.2
  by_cases hj : i.val+1 < n
  · let j : Fin n := ⟨i.val+1,hj⟩
    have hf := u.follows i j rfl
    refine ⟨j,Or.inr ?_⟩
    rw [forward, ite_eq_left (by omega : x.val ≤ (u.pt j).val)]
    omega
  · let j : Fin n := ⟨0,by omega⟩
    have hf := u.last i (by omega)
    have hm := u.first j rfl
    refine ⟨j,Or.inr ?_⟩
    unfold forward
    split <;> omega

theorem tape_or_vertex (g : Mesh L n h) (x : Torus L) :
    x ∈ tape g false ∨ x ∈ tape g true ∨ x ∈ interiors g := by
  obtain ⟨i,hi⟩ := g.hor.covers x.1
  obtain ⟨j,hj⟩ := g.ver.covers x.2
  by_cases hh : inside g.hor i x.1 ∨ inside g.ver j x.2
  · have ht : x ∈ tape g (colour (i,j)) :=
      Finset.mem_biUnion.mpr ⟨(i,j),Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,hj,hh⟩⟩
    cases he : colour (i,j) <;> simp [he] at ht <;> tauto
  obtain ⟨a,ha⟩ := near_border g.hor hi (not_or.mp hh).1
  obtain ⟨b,hb⟩ := near_border g.ver hj (not_or.mp hh).2
  exact Or.inr (Or.inr (Finset.mem_biUnion.mpr ⟨(a,b),Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha,hb⟩⟩))

theorem covered_all (hn : 100 ∣ n) : covered hn .univ = .univ := by
  ext i
  obtain ⟨a,ha⟩ := members_cover hn i
  exact iff_of_true (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,List.mem_toFinset.mpr ha⟩)
    (Finset.mem_univ _)

theorem moved_all (g : Mesh L n h) (hn : 100 ∣ n) :
    moved g hn .univ = interiors g := by rw [moved,covered_all]; rfl

theorem holes_join (g : Mesh L n h) (l l' : Finset (Torus n)) :
    holes g (l ∪ l') = holes g l ∪ holes g l' := by rw [holes,Finset.union_biUnion]; rfl

theorem moved_add (g : Mesh L n h) (hn : 100 ∣ n) (p : Finset (GroupIdx n)) (a : GroupIdx n) :
    moved g hn (insert a p) = region g hn a ∪ moved g hn p := by
  rw [moved,covered,Finset.biUnion_insert,holes_join]; rfl

theorem final_disjoint (g : Mesh L n h) (hn : 100 ∣ n) (l l' : Finset (Torus n)) :
    Disjoint (avail g hn false .univ l) (avail g hn true .univ l') := by
  rw [avail,avail,moved_all,Finset.disjoint_left]
  intro x hx hy
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨t,ht,he⟩ := Finset.mem_image.mp hy
  have he' : t = s := congrArg Prod.snd he
  subst t
  have hb := tape_or_vertex g s
  simp only [Finset.mem_compl, Finset.mem_union,not_or] at hs ht
  have hh := (hb.resolve_left hs.1).resolve_left ht.1
  simp [route,hh] at he

theorem omit_region {x : Torus L} {b : Bool} {a : GroupIdx n} {l : Finset (Torus n)}
    (hx : x ∈ (tape g b ∪ holes g (fullLoss hn a l))ᶜ) :
    x ∉ region g hn a := by
  rw [fullLoss,holes_join] at hx
  simp only [Finset.mem_compl,Finset.mem_union,not_or] at hx
  exact hx.2.2

theorem blocked_slot (r : Finset (Torus L)) (x : Slots L)
    (hh : x.2 ∉ r) : x ∉ layers r := fun hm => hh (Finset.mem_filter.mp hm).2

theorem forced_out (g : Mesh L n h) (hn : 100 ∣ n) (b : Bool) (p : Finset (GroupIdx n))
    (a : GroupIdx n) (l : Finset (Torus n)) :
    Disjoint (avail g hn b p (fullLoss hn a l)) (layers (region g hn a)) := by
  rw [avail,Finset.disjoint_left]
  intro x hx hy
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hx
  exact blocked_slot (region g hn a) (route b (moved g hn p) s) (omit_region hs) hy

theorem forced_slots (g : Mesh L n h) (hn : 100 ∣ n) (b : Bool) (p : Finset (GroupIdx n))
    (a : GroupIdx n) (l : Finset (Torus n)) :
    avail g hn b (insert a p) (fullLoss hn a l) = avail g hn b p (fullLoss hn a l) := by
  rw [avail,avail,moved_add]
  apply Finset.image_congr
  intro x hx
  simp [route,omit_region hx]

theorem forced_indep (hn : 100 ∣ n) (p : Finset (GroupIdx n)) (a : GroupIdx n)
    (r r' : RecordVec n) (hr : ∀ i, i ≠ a → r i = r' i) :
    fullLoss hn a (patternAt hn p r) = fullLoss hn a (patternAt hn p r') := by
  rw [← forced_insert hn p r a,← forced_insert hn p r' a,
      ← Finset.insert_erase (Finset.mem_insert_self a p)]
  rw [forced_insert,forced_insert]
  congr 1
  exact Finset.biUnion_congr rfl fun i hi => by rw [hr i (Finset.mem_erase.mp hi).1]

end TwoD.J
