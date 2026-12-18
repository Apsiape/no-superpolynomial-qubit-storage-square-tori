import LaneX.Branches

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


set_option maxHeartbeats 680000
variable {u k : ℕ} {b l : Bool} {a : Axes S} {s : Finset S}

/- Split an angular sector into its middle and two isolated ends. -/
def zonePiece (a : Axes S) (u k : ℕ) (b : Bool) (s : Finset S) (j : Option Bool) :=
  s.filter fun x => zoneId a u k b x = j

def ribbon (a : Axes S) (u k : ℕ) (b : Bool) (s : Finset S) := zonePiece a u k b s none

def endSites (a : Axes S) (u k : ℕ) (b : Bool) (s : Finset S) (l : Bool) :=
  zonePiece a u k b s (some l)

def bank (a : Axes S) (u : ℕ) (l : Bool) :=
  a.active.filter fun x => decide (a.R x < u) = l

theorem piece_disjoint {p q : Option Bool} (hne : p ≠ q) :
    Disjoint (zonePiece a u k b s p) (zonePiece a u k b s q) :=
  Finset.disjoint_left.mpr fun _ hp hq => hne
    ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)

theorem piece_inside (a : Axes S) (u k : ℕ) (b : Bool) (s : Finset S) (j : Option Bool) :
    zonePiece a u k b s j ⊆ s := Finset.filter_subset _ _

theorem ribbon_eq (a : Axes S) (u k : ℕ) (b : Bool) (s : Finset S) :
    ribbon a u k b s = middle a u k b ∩ s := by
  ext x
  by_cases h : x ∈ middle a u k b <;> simp [ribbon,zonePiece,zoneId,h]

theorem ribbon_middle (a : Axes S) (u k : ℕ) (b : Bool) (s : Finset S) :
    ribbon a u k b s ⊆ middle a u k b := by rw [ribbon_eq]; exact Finset.inter_subset_left

theorem end_bank (hs : s ⊆ a.active) (u k : ℕ) (b l : Bool) : endSites a u k b s l ⊆ bank a u l := by
  intro x hx
  obtain ⟨hx,hh⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hs hx,?_⟩
  unfold zoneId at hh
  split at hh
  · contradiction
  · exact Option.some.inj hh

theorem banks_disjoint (a : Axes S) (u : ℕ) : Disjoint (bank a u true) (bank a u false) :=
  Finset.disjoint_left.mpr fun _ hx hy => Bool.noConfusion
    ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)

theorem across_banks (a : Axes S) (u : ℕ) (l : Bool) : Disjoint (bank a u l) (bank a u (!l)) := by
  cases l
  · exact (banks_disjoint ..).symm
  · exact banks_disjoint ..

theorem split_by_bank (hs : s ⊆ a.active) (u : ℕ) :
    s = s ∩ bank a u true ∪ s ∩ bank a u false := by
  ext x
  by_cases h : x ∈ s
  · cases e : decide (a.R x < u) <;> simp only [bank,Finset.mem_union,Finset.mem_inter,
      Finset.mem_filter,h,hs h,e] <;> simp
  · simp [h]

theorem same_zone (a : Axes S) (u k : ℕ) (b : Bool) (s q : Finset S) :
    confinedTerm s q ∧ oneZone a u k b q ↔
      confinedTerm (ribbon a u k b s) q ∨ confinedTerm (endSites a u k b s true) q ∨
        confinedTerm (endSites a u k b s false) q := by
  have ht (j : Option Bool) (h : confinedTerm (zonePiece a u k b s j) q) :
      confinedTerm s q ∧ oneZone a u k b q :=
    ⟨⟨h.1,h.2.trans (piece_inside ..)⟩,fun _ hx _ hy =>
      (Finset.mem_filter.mp (h.2 hx)).2.trans (Finset.mem_filter.mp (h.2 hy)).2.symm⟩
  constructor
  · rintro ⟨⟨⟨x,hx⟩,hs⟩,hz⟩
    have h : confinedTerm (zonePiece a u k b s (zoneId a u k b x)) q :=
      ⟨⟨x,hx⟩,fun y hy => Finset.mem_filter.mpr ⟨hs hy,hz _ hy _ hx⟩⟩
    cases he : zoneId a u k b x with
    | none => rw [he] at h; exact .inl h
    | some l =>
      rw [he] at h
      cases l
      · exact .inr (.inr h)
      · exact .inr (.inl h)
  · rintro (h|h|h)
    · exact ht none h
    · exact ht (some true) h
    · exact ht (some false) h

variable {α : Axes (Torus L)} {v : Finset (Torus L)}

theorem slice_energy (F : Interaction e) (α : Axes (Torus L)) (u k : ℕ)
    (b : Bool) (v : Finset (Torus L)) :
    zoneStart F α u k b v = insideH F (ribbon α u k b v) +
      (insideH F (endSites α u k b v true) + insideH F (endSites α u k b v false)) := by
  unfold zoneStart insideH part
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have he := same_zone α u k b v (F.supp j)
  have hd {p q : Option Bool} (h : p ≠ q) :=
    confined_exclusive (a := F.supp j) (piece_disjoint (a := α) (u := u) (k := k)
      (b := b) (s := v) h)
  have h₁ := hd (show none ≠ some true by decide)
  have h₂ := hd (show none ≠ some false by decide)
  have h₃ := hd (show some true ≠ some false by decide)
  have hgen {P Q R T : Prop} [Decidable P] [Decidable Q] [Decidable R] [Decidable T]
      (hp : P ↔ Q ∨ R ∨ T) (hqr : Q → ¬ R) (hqt : Q → ¬T) (hrt : R → ¬T) :
      (if P then F.term j else 0) = (if Q then F.term j else 0) +
      ((if R then F.term j else 0) + (if T then F.term j else 0)) := by
    by_cases hq : Q
    · simp [hp,hq,hqr hq,hqt hq]
    by_cases hr : R
    · simp [hp,hq,hr,hrt hr]
    simp [hp,hq,hr]
  exact @hgen _ _ _ _ (Classical.propDecidable _) (Classical.propDecidable _)
    (Classical.propDecidable _) (Classical.propDecidable _) he h₁ h₂ h₃

def blockG (F : Interaction e) (v : Finset (Torus L)) := boltz (1/2) (insideH F v)

theorem block_local (F : Interaction e) (v : Finset (Torus L)) : Supported e v (blockG F v) :=
  half_local (inside_local F v)

theorem block_self (F : Interaction e) (v : Finset (Torus L)) : (blockG F v)ᴴ = blockG F v :=
  (boltz_herm (show (insideH F v).IsHermitian from part_herm F _) _).eq

theorem slice_G (F : Interaction e) (α : Axes (Torus L)) (u k : ℕ)
    (b : Bool) (v : Finset (Torus L)) :
    zoneG F α u k b v = blockG F (ribbon α u k b v) *
      (blockG F (endSites α u k b v true) * blockG F (endSites α u k b v false)) := by
  have hc {p q : Option Bool} (h : p ≠ q) :=
    (supported_prod _ _ _ _ (inside_local F _) (inside_local F _)).2
      (piece_disjoint (a := α) (u := u) (k := k) (b := b) (s := v) h)
  rw [zoneG,slice_energy]
  unfold ribbon endSites
  rw [half_sum ((hc (show none ≠ some true by decide)).add_right
    (hc (show none ≠ some false by decide))),half_sum (hc (show some true ≠ some false by decide))]
  rfl

end TwoD.X
