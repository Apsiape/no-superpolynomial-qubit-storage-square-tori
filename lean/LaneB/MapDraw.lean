import LaneB.Draw
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

def chosen (b : Bool) (s t : Finset (Torus L)) := t.image (route b s)

theorem chosen_iff {b : Bool} {s t : Finset (Torus L)} {p : Slots L} :
    p ∈ chosen b s t ↔ p.2 ∈ t ∧ p = route b s p.2 := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact ⟨hx,rfl⟩
  · rintro ⟨hp,hq⟩
    exact Finset.mem_image.mpr ⟨_,hp,hq.symm⟩

theorem chosen_mono {s t u : Finset (Torus L)} {b : Bool} (h : t ⊆ u) :
    chosen b s t ⊆ chosen b s u := Finset.image_mono _ h

theorem chosen_out {b : Bool} {s t : Finset (Torus L)} {i j : Config (doubled e)} :
    (∀ p ∉ chosen b s t, i p = j p) ↔
      (∀ x, i (otherRoute b s x) = j (otherRoute b s x)) ∧
      ∀ x ∉ t, i (route b s x) = j (route b s x) := by
  constructor
  · intro h
    constructor
    · intro x
      apply h
      intro h'
      have he := congrArg Prod.fst (chosen_iff.mp h').2
      change (!(route b s x).1) = (route b s x).1 at he
      cases hv : (route b s x).1 <;> simp [hv] at he
    · exact fun x hx => h _ fun hp => hx (chosen_iff.mp hp).1
  · rintro ⟨hu,hv⟩ p hp
    rcases either_route b s p with h|h
    · have hx : p.2 ∉ t := fun h' => hp (chosen_iff.mpr ⟨h',h⟩)
      rw [h]
      exact hv _ hx
    · rw [h];exact hu _

theorem value_heq {α : Type} {β : α → Type} (i : ∀ a, β a) {a b : α} (h : a = b) : HEq (i a) (i b) := by subst b; rfl

def unpick (e : Sites (Torus L)) (b : Bool) (s t : Finset (Torus L)) :
    Piece (doubled e) (chosen b s t) ≃ Piece e t where
  toFun i := fun x => i ⟨route b s x,Finset.mem_image_of_mem _ x.property⟩
  invFun i := fun p => i ⟨p.val.2,(chosen_iff.mp p.property).1⟩
  left_inv i := by
    funext p
    have he : (⟨route b s p.val.2,Finset.mem_image_of_mem _ (chosen_iff.mp p.property).1⟩ :
        chosen b s t) = p := Subtype.ext (chosen_iff.mp p.property).2.symm
    exact eq_of_heq (value_heq i he)
  right_inv i := rfl

theorem drawn_embed (b : Bool) (s t : Finset (Torus L)) (A : Op (Piece e t)) :
    drawn e b s (embed e t A) =
      embed (doubled e) (chosen b s t) (A.submatrix (unpick e b s t) (unpick e b s t)) := by
  ext i j
  rw [embed_out]
  simp only [chosen_out]
  change (if ∀ x, i (otherRoute b s x) = j (otherRoute b s x) then
    embed e t A (splitCfg e b s i).1 (splitCfg e b s j).1 else 0) = _
  rw [embed_out]
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem drawn_support {T : Alg e} {t : Finset (Torus L)} (ht : Supported e t T)
    (b : Bool) (s : Finset (Torus L)) :
    Supported (doubled e) (chosen b s t) (drawn e b s T) := by
  obtain ⟨A,rfl⟩ := ht
  exact ⟨_,drawn_embed b s t A⟩

theorem chosen_exists {b : Bool} {s t : Finset (Torus L)} {A : Alg (doubled e)}
    (ha : Supported (doubled e) (chosen b s t) A) :
    ∃ T : Alg e, Supported e t T ∧ drawn e b s T = A := by
  obtain ⟨B,rfl⟩ := ha
  let p := unpick e b s t
  refine ⟨embed e t (B.submatrix p.symm p.symm),⟨_,rfl⟩,?_⟩
  rw [drawn_embed]
  congr 1
  ext i j
  simp [p]


end TwoD.B
