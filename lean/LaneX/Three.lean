import LaneB.IslandCoordinates
import LaneB.BandRead

noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.X
open TwoD.B
open TwoD.J (Mesh Slots doubled drawn route layers original)

set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z m : ℕ} {r J β C c A B H Q q : ℝ} {t : PerRates}

set_option maxHeartbeats 480000


open TwoD.J (JointSpace)
set_option maxHeartbeats 620000
variable {Z Y : Finset S}

def sizeOfPart (d : Sites S) (s : Finset S) := Fintype.card (Piece d s)
abbrev Label (d : Sites S) (s : Finset S) := Fin (sizeOfPart d s)
abbrev Triple (d : Sites S) (Z Y : Finset S) :=
  JointSpace (sizeOfPart d (Z ∪ Y)ᶜ) (sizeOfPart d Z) (sizeOfPart d Y)

def partLabel (d : Sites S) (s : Finset S) : Label d s ≃ Piece d s :=
  (Fintype.equivFin _).symm

theorem size_positive (d : Sites S) (s : Finset S) : 0 < sizeOfPart d s :=
  Fintype.card_pos_iff.mpr ⟨fun x => ⟨0,d.pos x.val⟩⟩

def labelAt (s : Finset S) (x : Config d) : Label d s :=
  (partLabel d s).symm (restrictCfg s x)

def encode3 (Z Y : Finset S) (x : Config d) : Triple d Z Y :=
  ((labelAt (Z ∪ Y)ᶜ x,labelAt Z x),labelAt Y x)

def decode3 (x : Triple d Z Y) : Config d := fun i =>
  if hz : i ∈ Z then partLabel d Z x.1.2 ⟨i,hz⟩ else
  if hy : i ∈ Y then partLabel d Y x.2 ⟨i,hy⟩ else
    partLabel d (Z ∪ Y)ᶜ x.1.1 ⟨i,Finset.mem_compl.mpr
      (fun h => (Finset.mem_union.mp h).elim hz hy)⟩

theorem atZ (x : Triple d Z Y) : restrictCfg Z (decode3 x) = partLabel d Z x.1.2 := by
  funext i
  simp only [restrictCfg,decode3,dite_eq_left i.property]

theorem atY (hd : Disjoint Z Y) (x : Triple d Z Y) :
    restrictCfg Y (decode3 x) = partLabel d Y x.2 := by
  funext i
  simp only [restrictCfg,decode3,dite_eq_right (Finset.disjoint_right.mp hd i.property),dite_eq_left i.property]

theorem atJ (x : Triple d Z Y) :
    restrictCfg (Z ∪ Y)ᶜ (decode3 x) = partLabel d (Z ∪ Y)ᶜ x.1.1 := by
  funext i
  have ht := Finset.mem_compl.mp i.property
  simp only [restrictCfg,decode3,dite_eq_right (show i.val ∉ Z from fun h => ht
    (Finset.mem_union_left _ h)),dite_eq_right (show i.val ∉ Y from fun h => ht (Finset.mem_union_right _ h))]

def split3 (d : Sites S) (hd : Disjoint Z Y) : Triple d Z Y ≃ Config d where
  toFun := decode3
  invFun := encode3 Z Y
  left_inv := by
    intro x
    simp only [encode3,labelAt,atZ,atY hd,atJ,Equiv.symm_apply_apply]
  right_inv := by
    intro x
    funext i
    simp only [encode3,labelAt,decode3,Equiv.apply_symm_apply,restrictCfg]
    split_ifs <;> rfl

theorem restrict_eq (s : Finset S) (x y : Config d) :
    (∀ i ∈ s, x i = y i) ↔ restrictCfg s x = restrictCfg s y := by
  constructor
  · intro h; exact funext fun i => h _ i.property
  · intro h i hi; exact congrFun h ⟨i,hi⟩

theorem atZ_eq (x y : Triple d Z Y) :
    (∀ i ∈ Z, decode3 x i = decode3 y i) ↔ x.1.2 = y.1.2 := by
  rw [restrict_eq,atZ,atZ,Equiv.apply_eq_iff_eq]

theorem atY_eq (hd : Disjoint Z Y) (x y : Triple d Z Y) :
    (∀ i ∈ Y, decode3 x i = decode3 y i) ↔ x.2 = y.2 := by
  rw [restrict_eq,atY hd,atY hd,Equiv.apply_eq_iff_eq]

theorem atJ_eq (x y : Triple d Z Y) :
    (∀ i ∈ (Z ∪ Y)ᶜ, decode3 x i = decode3 y i) ↔ x.1.1 = y.1.1 := by
  rw [restrict_eq,atJ,atJ,Equiv.apply_eq_iff_eq]

theorem atZY_eq (hd : Disjoint Z Y) (x y : Triple d Z Y) :
    (∀ i ∈ Z ∪ Y, decode3 x i = decode3 y i) ↔ x.1.2 = y.1.2 ∧ x.2 = y.2 := by
  rw [← atZ_eq,← atY_eq hd]
  simp [Finset.mem_union,or_imp,forall_and]

theorem atJZ_eq (x y : Triple d Z Y) :
    (∀ i ∉ Y, decode3 x i = decode3 y i) ↔ x.1.1 = y.1.1 ∧
      ∀ i ∈ Z, i ∉ Y → decode3 x i = decode3 y i := by
  rw [← atJ_eq]
  simp only [Finset.mem_compl,Finset.mem_union]
  constructor
  · exact fun h => ⟨fun i hi => h i fun t => hi (.inr t),fun i _ => h i⟩
  · rintro ⟨h₁,h₂⟩ i hi
    by_cases h : i ∈ Z
    · exact h₂ i h hi
    · exact h₁ i (by tauto)

theorem untilY (hd : Disjoint Z Y) (x y : Triple d Z Y) :
    (∀ i ∉ Y, decode3 x i = decode3 y i) ↔ x.1 = y.1 := by
  rw [atJZ_eq,Prod.ext_iff,← atZ_eq]
  exact and_congr_right fun _ => ⟨fun h i hi => h i hi (Finset.disjoint_left.mp hd hi),fun h i hi _ => h i hi⟩

theorem nearY (hd : Disjoint Z Y) (x y : Triple d Z Y) :
    (∀ i ∉ Z, decode3 x i = decode3 y i) ↔ x.1.1 = y.1.1 ∧ x.2 = y.2 := by
  rw [← atJ_eq,← atY_eq hd]
  simp only [Finset.mem_compl,Finset.mem_union]
  constructor
  · exact fun h => ⟨fun i hi => h i fun t => hi (.inl t),
      fun i hi => h i (Finset.disjoint_right.mp hd hi)⟩
  · rintro ⟨h₁,h₂⟩ i hi
    by_cases h : i ∈ Y
    · exact h₂ i h
    · exact h₁ i (by tauto)

end TwoD.X
