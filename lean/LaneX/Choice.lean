import LaneX.Parts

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


open TwoD.J (Axes sideCollar chart tape posSquare inner outer slab shorter vertex separated_band)
set_option maxHeartbeats 810000
variable {i : Torus n} {f : TwoD.J.Frame e n} {l b : Bool} {u k : ℕ} {E : ℝ → ℝ}

def wingA (g : Mesh L n h) (f : TwoD.J.Frame e n) (i : Torus n) (b : Bool) (u k : ℕ) (l : Bool) :=
  endSites (chart g f i) u k (shorter h u) (sector g i (!b)) l

def wingB (g : Mesh L n h) (f : TwoD.J.Frame e n) (i : Torus n) (b : Bool) (u k : ℕ) (l : Bool) :=
  endSites (chart g f i) u k false (sector g i b) l

def centerG (g : Mesh L n h) (F : Interaction e) (i : Torus n) (l : Bool) : Alg e :=
  if l then middleG g F i else 1

def endData (g : Mesh L n h) (F : Interaction e) (f : TwoD.J.Frame e n) (i : Torus n) (b : Bool)
    (u k : ℕ) (l : Bool) (X Y D : Alg e) : Five e where
  ga := blockG F (wingA g f i b u k l)
  gb := blockG F (wingB g f i b u k l) * centerG g F i l
  ha := X
  hb := Y
  clean := D

theorem center_local (g : Mesh L n h) (F : Interaction e) (i : Torus n) (l : Bool) :
    Supported e (centralSites g i) (centerG g F i l) := by
  cases l
  · exact sup_one _ _
  · exact block_local _ _

theorem center_bank (hh : 0 < h) (hu : 54*h ≤ u) (g : Mesh L n h)
    (F : Interaction e) (f : TwoD.J.Frame e n) (i : Torus n) (l : Bool) :
    Supported e (bank (chart g f i) u l) (centerG g F i l) := by
  cases l
  · exact sup_one _ _
  · exact supported_mono (central_bank hh hu ..) (center_local g F i true)

theorem clean_place (g : Mesh L n h) (f : TwoD.J.Frame e n) (i : Torus n) (b : Bool)
    (u k : ℕ) (l : Bool) {D : Alg e} (hd : Supported e (dry (chart g f i) u k l) D)
    {w : Finset (Torus L)} (hw : w ⊆ slab (chart g f i) u k 2) :
    Supported e ((zoneA g f i b u k ∪ zoneB g f i b u k) ∪ w)ᶜ D :=
  inside_compl ((separated_band _ _ _).mono (bank_dry _ _ _ _).2
    (Finset.union_subset (Finset.union_subset (ribbon_slab ..) (ribbon_slab ..)) hw)) hd

theorem center_control (hh : 0 < h) (hs : Sheet d₀ r J z F) (g : Mesh L n h) (i : Torus n)
    (E : ℝ → ℝ) (l : Bool) : Controlled (reserve E J z h) (centerG g F i l) := by
  cases l
  · letI := config_ne e
    exact control_one _ (reserve_nn ..)
  · exact block_control hs hh (show centralSites g i ⊆ vertex g i from Finset.sdiff_subset) E

theorem end_valid (hh : 0 < h) (hu : 54*h ≤ u) (hs : Sheet d₀ r J z F)
    {X Y D : Alg e}
    (hx : Ends (chart g f i) u k (growthCost E) (reserve E J z h) (sector g i (!b)) X l)
    (hy : Ends (chart g f i) u k (growthCost E) (reserve E J z h) (sector g i b) Y l)
    (hd : Supported e (dry (chart g f i) u k l) D) (hc : Controlled Q D) :
    let R := endData g F f i b u k l X Y D
    LocalFive (bank (chart g f i) u l) R ∧
      Shape e (sector g i (!b)) (sector g i b) (zoneA g f i b u k) (zoneB g f i b u k)
        (sideCollar (chart g f i) u k l) R ∧
      Paid (reserve E J z h) Q R := by
  let a := chart g f i
  let v := wingA g f i b u k l
  let w := wingB g f i b u k l
  let t := zoneB g f i b u k
  let s := zoneA g f i b u k
  have h₁ : v ⊆ sector g i (!b) := piece_inside ..
  have h₂ : w ⊆ sector g i b := piece_inside ..
  have h₃ : s ⊆ sector g i (!b) := piece_inside ..
  have h₄ : t ⊆ sector g i b := piece_inside ..
  have h₅ : Disjoint v s := piece_disjoint (by simp)
  have h₆ : Disjoint w t := piece_disjoint (by simp)
  have hb (c : Bool) : sector g i c ⊆ a.active :=
    Finset.inter_subset_left.trans Finset.subset_union_left
  have hg : Disjoint (w ∪ centralSites g i) (sector g i (!b) ∪ t) :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
      ⟨(sectors_disjoint g i b).symm.mono_left h₂,h₆⟩,
      Finset.disjoint_union_right.mpr ⟨(sector_central ..).symm,
        (sector_central g i b).symm.mono_right h₄⟩⟩
  refine ⟨⟨?_,?_,?_,?_,?_⟩,⟨h₃,h₄,sectors_disjoint ..,?_,?_,keep_both hx.side hx.collar,
      keep_both hy.side hy.collar,clean_place g f i b u k l hd (collar_slab ..)⟩,
    ⟨block_control hs hh (h₁.trans Finset.inter_subset_left) E,
      controlled_mul (block_control hs hh (h₂.trans Finset.inter_subset_left) E)
        (center_control hh hs g i E l),hx.bound,hy.bound,hc⟩⟩
  · exact supported_mono (end_bank (hb _) ..) (block_local F v)
  · exact sup_mul (supported_mono (end_bank (hb _) ..) (block_local F w)) (center_bank hh hu ..)
  · exact supported_mono (bank_collar ..) hx.collar
  · exact supported_mono (bank_collar ..) hy.collar
  · exact supported_mono (bank_dry _ _ _ _).1 hd
  · exact keep_both (inside_compl h₅ (block_local F v)) (supported_mono h₁ (block_local F v))
  · exact inside_compl hg (supported_prod _ _ _ _ (block_local F w) (center_local g F i l)).1

theorem two_centers (g : Mesh L n h) (F : Interaction e) (f : TwoD.J.Frame e n)
    (i : Torus n) (b : Bool) (u k : ℕ) (X Y D X' Y' D' : Alg e) :
    let R := times (endData g F f i b u k true X Y D) (endData g F f i b u k false X' Y' D')
    zoneG F (chart g f i) u k (shorter h u) (sector g i (!b)) = blockG F (zoneA g f i b u k)*R.ga ∧
    zoneG F (chart g f i) u k false (sector g i b)*middleG g F i = blockG F (zoneB g f i b u k)*R.gb := by
  dsimp only [times,endData,centerG,ite_true,Bool.false_eq_true,ite_false]
  simp only [slice_G, ↓reduceIte, Bool.false_eq_true,mul_one]
  refine ⟨rfl,?_⟩
  have hd : Disjoint (centralSites g i) (wingB g f i b u k false) :=
    (sector_central g i b).symm.mono_right (piece_inside ..)
  have hc := commute_of (show Supported e (centralSites g i) (middleG g F i) from block_local F _)
    (block_local F _) hd
  unfold wingB zoneB at *
  simp only [mul_assoc,hc.eq]

end TwoD.X
