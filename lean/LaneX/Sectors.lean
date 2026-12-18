import LaneX.Rotation

noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.X
open TwoD.B TwoD.J

set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z m : ℕ} {r J β C c A B H Q q : ℝ} {t : PerRates}

set_option maxHeartbeats 250000

variable {i : Torus n} {b : Bool} {x : Torus L}

theorem here_unique {u : Lines L n h} {i j : Fin n} {a : Fin L}
    (hi : here u i a) (hj : here u j a) : i = j := by
  unfold here at *
  rcases lt_trichotomy i.val j.val with h|h|h
  · have := u.span i j h; omega
  · exact Fin.ext h
  · have := u.span j i h; omega

theorem tape_from_here (g : Mesh L n h) (hh : here g.hor i.1 x.1) (hv : here g.ver i.2 x.2) :
    x ∈ tape g b ↔ colour i = b ∧ (inside g.hor i.1 x.1 ∨ inside g.ver i.2 x.2) := by
  constructor
  · intro hx
    obtain ⟨j,hj,hj'⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨h₁,h₂,h₃⟩ := (Finset.mem_filter.mp hj').2
    have he : i = j := Prod.ext (here_unique hh h₁) (here_unique hv h₂)
    subst j
    exact ⟨(Finset.mem_filter.mp hj).2,h₃⟩
  · rintro ⟨he,hi⟩
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh,hv,hi⟩⟩

theorem tape_disjoint (g : Mesh L n h) (b : Bool) :
    Disjoint (tape g (!b)) (tape g b) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,h₁⟩ := g.hor.covers x.1
  obtain ⟨j,h₂⟩ := g.ver.covers x.2
  have h₃ := ((tape_from_here (i := (i,j)) g h₁ h₂).mp hx).1
  have h₄ := ((tape_from_here (i := (i,j)) g h₁ h₂).mp hy).1
  have ht := h₃.symm.trans h₄
  cases b <;> contradiction

def sector (g : Mesh L n h) (i : Torus n) (b : Bool) :=
  vertex g i ∩ tape g b

def centralSites (g : Mesh L n h) (i : Torus n) :=
  vertex g i \ (tape g false ∪ tape g true)

theorem sectors_disjoint (g : Mesh L n h) (i : Torus n) (b : Bool) :
    Disjoint (sector g i (!b)) (sector g i b) :=
  (tape_disjoint g b).mono Finset.inter_subset_right Finset.inter_subset_right

theorem sector_central (g : Mesh L n h) (i : Torus n) (b : Bool) :
    Disjoint (sector g i b) (centralSites g i) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  apply (Finset.mem_sdiff.mp hy).2
  have ht := (Finset.mem_inter.mp hx).2
  cases b
  · exact Finset.mem_union_left _ ht
  · exact Finset.mem_union_right _ ht

def confinedTerm (s a : Finset S) := a.Nonempty ∧ a ⊆ s

def stays (g : Mesh L n h) (i : Torus n) (a : Finset (Torus L)) :=
  confinedTerm (centralSites g i) a ∨ ∃ b : Bool, confinedTerm (sector g i b) a

def sectorsH (g : Mesh L n h) (F : Interaction e) (i : Torus n) :=
  part F (fun j => stays g i (F.supp j))

def angularList (g : Mesh L n h) (F : Interaction e) (i : Torus n) (j : Fin F.count) :=
  confinedTerm (vertex g i) (F.supp j) ∧ ¬stays g i (F.supp j)

theorem stays_in {a : Finset (Torus L)} (hs : stays g i a) :
    confinedTerm (vertex g i) a := by
  rcases hs with hs|⟨b,hs⟩
  · exact ⟨hs.1,hs.2.trans Finset.sdiff_subset⟩
  · exact ⟨hs.1,hs.2.trans Finset.inter_subset_left⟩

def sectors (g : Mesh L n h) (e : Sites (Torus L)) (F : Interaction e) : Base g e where
  K := sectorsH g F
  herm := fun _ => part_herm F _
  supp := fun _ => part_local F fun _ hs => (stays_in hs).2

theorem sector_cut (g : Mesh L n h) (F : Interaction e) (i : Torus n) :
    ListCut F (sectorsH g F i) (angularV g F (sectors g e F) i) (angularList g F i) := by
  refine ⟨?_,fun j hj => hj.1.1,fun j => stays g i (F.supp j),rfl,fun j hj h' => h'.2 hj⟩
  change insideH F (vertex g i) - sectorsH g F i = _
  unfold insideH sectorsH part
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hin := stays_in (g := g) (i := i) (a := F.supp j)
  by_cases hs : stays g i (F.supp j)
  · have hx := hin hs
    simp only [angularList,hs,confinedTerm] at hx ⊢
    simp [hx]
  · simp [angularList,hs,confinedTerm]

theorem sector_angular (g : Mesh L n h) (F : Interaction e) : Angular g F (sectors g e F) :=
  fun i => ⟨_,sector_cut g F i⟩

theorem confined_exclusive {s t a : Finset S} (hd : Disjoint s t)
    (hs : confinedTerm s a) : ¬confinedTerm t a := by
  obtain ⟨⟨x,hx⟩,ha⟩ := hs
  exact fun ht => Finset.disjoint_left.mp hd (ha hx) (ht.2 hx)

theorem sector_energy (g : Mesh L n h) (F : Interaction e) (i : Torus n) (b : Bool) :
    sectorsH g F i = insideH F (sector g i (!b)) + insideH F (sector g i b)
      + insideH F (centralSites g i) := by
  unfold sectorsH insideH part
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have he : stays g i (F.supp j) ↔ confinedTerm (sector g i (!b)) (F.supp j) ∨
      confinedTerm (sector g i b) (F.supp j) ∨ confinedTerm (centralSites g i) (F.supp j) := by
    cases b <;> simp [stays,Bool.exists_bool] <;> tauto
  have h₁ := confined_exclusive (a := F.supp j) (sectors_disjoint g i b)
  have h₂ := confined_exclusive (a := F.supp j) (sector_central g i (!b))
  have h₃ := confined_exclusive (a := F.supp j) (sector_central g i b)
  have hgen {P Q R T : Prop} [Decidable P] [Decidable Q] [Decidable R] [Decidable T]
      (hp : P ↔ Q ∨ R ∨ T) (hqr : Q → ¬ R) (hqt : Q → ¬T) (hrt : R → ¬T) :
      (if P then F.term j else 0) = (if Q then F.term j else 0) +
      (if R then F.term j else 0) + (if T then F.term j else 0) := by
    by_cases hq : Q
    · simp [hp,hq,hqr hq,hqt hq]
    by_cases hr : R
    · simp [hp,hq,hr,hrt hr]
    simp [hp,hq,hr]
  exact @hgen _ _ _ _ (Classical.propDecidable _) (Classical.propDecidable _)
    (Classical.propDecidable _) (Classical.propDecidable _) he h₁ h₂ h₃

def sectorG (g : Mesh L n h) (F : Interaction e) (i : Torus n) (b : Bool) :=
  boltz (1/2) (insideH F (sector g i b))

def middleG (g : Mesh L n h) (F : Interaction e) (i : Torus n) :=
  boltz (1/2) (insideH F (centralSites g i))

theorem sector_halves (g : Mesh L n h) (F : Interaction e) (i : Torus n) (b : Bool) :
    boltz (1/2) (sectorsH g F i) = sectorG g F i (!b) * sectorG g F i b * middleG g F i := by
  have h₁ := inside_local F (sector g i (!b))
  have h₂ := inside_local F (sector g i b)
  have h₃ := inside_local F (centralSites g i)
  rw [sector_energy g F i b,
    half_sum (((supported_prod _ _ _ _ h₁ h₃).2 (sector_central g i (!b))).add_left
      ((supported_prod _ _ _ _ h₂ h₃).2 (sector_central g i b))),
    half_sum ((supported_prod _ _ _ _ h₁ h₂).2 (sectors_disjoint g i b))]
  rfl

end TwoD.X
