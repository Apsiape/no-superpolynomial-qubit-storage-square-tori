import LaneX.Raw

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


open TwoD.J (chart tape vertex bandSites sideCollar slab)
set_option maxHeartbeats 1200000
variable {i : Torus n} {f : TwoD.J.Frame e n} {b : Bool} {u k : ℕ} {E : ℝ → ℝ}
variable {a s t : Finset (Torus L)} {P : Alg (doubled e)} {R T : Five e}
variable {D : Alg e}

structure Threshold (d₀ : ℕ) (r J : ℝ) (z : ℕ) (E : ℝ → ℝ) (H : ℝ) : Prop where
  dim : (d₀:ℝ) ≤ H
  radius : r ≤ H
  weight : J ≤ H
  count : (z:ℝ) ≤ H
  cond : 24*fuel E J z+48 ≤ H
  test : 2*growthCost E 1 ≤ H

theorem threshold_exists (d₀ : ℕ) (r J : ℝ) (z : ℕ) (E : ℝ → ℝ) (H₀ : ℝ) :
    ∃ H, H₀ ≤ H ∧ Threshold d₀ r J z E H := by
  let H := max H₀ (max (d₀:ℝ) (max r (max J (max (z:ℝ)
    (max (24*fuel E J z+48) (2*growthCost E 1))))))
  refine ⟨H,le_max_left ..,?_⟩
  constructor <;> simp only [H,le_max_iff,le_refl] <;> tauto

theorem banks_cup {v w : Finset (Torus L)} (hd : Disjoint v w)
    (he : s = s ∩ v ∪ s ∩ w) (a : Finset (Torus L)) (hR : LocalFive v R) (hT : LocalFive w T) :
    ∃ P, Cup e s P ∧ Supported e v (datum a P R) ∧ Supported e w (datum a P T) ∧
      datum a P (times R T) = datum a P T * datum a P R := by
  obtain ⟨P,hp⟩ := cup_exists e (s ∩ v)
  obtain ⟨Q,hq⟩ := cup_exists e (s ∩ w)
  exact ⟨_,he.symm ▸ (cup_union hp hq (hd.mono Finset.inter_subset_right Finset.inter_subset_right)),
    pair_split hR hT hp hq Finset.inter_subset_right Finset.inter_subset_right hd a⟩

theorem exit_right {R : Alg e} (hs : s ⊆ sector g i (!b))
    (hr : Supported e (bank (chart g f i) u true) R)
    (hv : Supported e (s ∪ (sector g i (!b))ᶜ) R) (t : Finset (Torus L)) :
    Supported e ((s ∪ t) ∪ exitSites g f i b u (s ∪ t)) R := by
  apply supported_mono _ (keep_both hr hv)
  intro x hx
  simp only [exitSites,Finset.mem_union,Finset.mem_inter,Finset.mem_compl,Finset.mem_sdiff] at hx ⊢
  tauto

theorem realize (hs : Sheet d₀ r J z F) (hh : 0 < h) (hr : ⌈r⌉₊ ≤ h)
    (hH : Threshold d₀ r J z E H)
    (hA : s ⊆ sector g i (!b)) (hB : t ⊆ sector g i b)
    (hr' : LocalFive (bank (chart g f i) u true) R)
    (ht' : LocalFive (bank (chart g f i) u false) T)
    (h₁ : Shape e (sector g i (!b)) (sector g i b) s t (sideCollar (chart g f i) u k true) R)
    (h₂ : Shape e (sector g i (!b)) (sector g i b) s t (sideCollar (chart g f i) u k false) T)
    (h₃ : Supported e ((s ∪ t) ∪ (sideCollar (chart g f i) u k true ∪
      sideCollar (chart g f i) u k false))ᶜ R.clean)
    (h₄ : Supported e ((s ∪ t) ∪ (sideCollar (chart g f i) u k true ∪
      sideCollar (chart g f i) u k false))ᶜ T.clean)
    (h₅ : Growth (chart g f i) (growthCost E) R.ha) (h₆ : Growth (chart g f i) (growthCost E) R.hb)
    (h₇ : Growth (chart g f i) (growthCost E) (times R T).ha)
    (h₈ : Growth (chart g f i) (growthCost E) (times R T).hb)
    (h₉ : Paid (reserve E J z h) (reserve E J z h + 12*h) R)
    (h₀ : Paid (reserve E J z h) Q T) :
    let a := sector g i (!b)
    ∃ P X Y, Cup e s P ∧ RawBand g f i u k (s ∪ t) (exitSites g f i b u (s ∪ t)) H
      (isolate F s t) X Y (pairedState a P (blockG F s*(times R T).ga) (blockG F t*(times R T).gb)
        (times R T).ha (times R T).hb (times R T).clean) := by
  let a := sector g i (!b)
  let α := chart g f i
  have hab := sectors_disjoint g i b
  have hd := hab.mono hA hB
  have hy : s ⊆ α.active := hA.trans (Finset.inter_subset_left.trans Finset.subset_union_left)
  obtain ⟨P,hp,hR,hT,he⟩ := banks_cup (banks_disjoint α u) (split_by_bank hy u) a hr' ht'
  have hR' := shape_sites h₁ hp
  have hT' := shape_sites h₂ hp
  have h₁₂ := shape_combine h₁ h₂ h₃ h₄
  have ha : s ⊆ tape g (!b) := hA.trans Finset.inter_subset_right
  have hb : t ⊆ tape g b := hB.trans Finset.inter_subset_right
  have he' := shape_front h₁₂
  refine ⟨P,datum a P T,datum a P R,hp,
    isolate_sheet hs _ _ hH.dim hH.radius hH.weight hH.count,
    isolate_quadrants hh hs hr hA hB,isolate_local F hd,?_,
    ⟨inside_compl ((banks_disjoint ..).symm.mono_right Finset.sdiff_subset) hT,hT'.2⟩,
    ⟨exit_right hA hR hR'.1 _,hR'.2⟩,⟨_,shape_cost h₂ hp h₀⟩,
    ⟨_,shape_cost h₁ hp h₉,cap_cost hh E J z hH.cond⟩,
    commute_of hT hR (banks_disjoint ..).symm,?_,shape_test h₁ hp ha hb h₅ h₆ hH.test⟩
  · have hk : Supported e sᶜ (times R T).gb := supported_mono
      (Finset.compl_subset_compl.mpr Finset.subset_union_left) he'.2.2.2.1
    rw [isolate_G F hd,← he]
    exact pair_lift hp hA (hab.symm.mono_left hB) (block_local F s) (block_local F t)
      (block_self F s) he'.2.2.1 hk
  · rw [← he]
    exact shape_test h₁₂ hp ha hb h₇ h₈ hH.test

end TwoD.X
