import LaneX.Realize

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


open TwoD.J (chart tape vertex bandSites sideCollar slab Placed before posSquare branch
  Trail Layout Trial CutTests trialLo trialHi orderWindow)
set_option maxHeartbeats 1800000
variable {i : Torus n} {f : TwoD.J.Frame e n} {b : Bool} {u k : ℕ} {E : ℝ → ℝ}
variable {a s t : Finset (Torus L)} {P : Alg (doubled e)}
variable {D : Alg e}

def RawTests (h u : ℕ) (T : Trial e) (M : TwoD.J.Auxiliary e) (D actual split : Alg e) :=
  ∀ ε x : ℝ, 0 ≤ ε → ε ≤ 1 → 0 ≤ x → CutTests h u T M D ε x →
    OrderBand ((trialLo h u ε x)^2*(1-ε)) ((trialHi h u ε x)^2*(1+ε)) actual split

def Realization (g : Mesh L n h) (f : TwoD.J.Frame e n) (i : Torus n) (b : Bool) (u k : ℕ)
    (H : ℝ) (G : Alg e) (T : Trial e) (M : TwoD.J.Auxiliary e) (D : Alg e)
    (Z : Finset (Torus L)) :=
  ∃ Y K X W V A U P, RawBand g f i u k Z Y H K X W V ∧ RawTests h u T M D A V ∧
    Exposed g f i b Z Y G (posSquare (branch h u T D)) A U P

theorem exhibit (hs : Sheet d₀ r J z F) (hh : 0 < h) (hr : ⌈r⌉₊ ≤ h)
    (hH : Threshold d₀ r J z E H) (hu : 54*h ≤ u) (hu' : u ≤ 66*h)
    (hk : k ≤ h) (hl : Layout (chart g f i) h u k)
    (R : Recipe g F (chart g f i) i b u k E A B)
    (hf : Funding (chart g f i) u k (reserve E J z h) R.M)
    (ht : Trail e (chart g f i) k (54*h) D u) (hD : IsUnit D)
    (h₁ : ‖D‖ ≤ Real.exp ((u:ℝ)-54*h)) (h₂ : ‖D⁻¹‖ ≤ Real.exp ((u:ℝ)-54*h))
    (hp : Placed (chart g f i) h u k (trialOf R) (auxOf R) D) :
    Realization g f i b u k H (boltz (1/2) (sectorsH g F i)) (trialOf R) (auxOf R) D
      (bandSites g f i b u k) := by
  let a := sector g i (!b)
  let α := chart g f i
  let s := zoneA g f i b u k
  let t := zoneB g f i b u k
  have ha : s ⊆ a := piece_inside ..
  have hb : t ⊆ sector g i b := piece_inside ..
  obtain ⟨X,X',he,hx,hx'⟩ := ends_of_hat hh hu' hk hl R.first J z
  obtain ⟨Y,Y',he',hy,hy'⟩ := ends_of_hat hh hu' hk hl R.second J z
  obtain ⟨M,N,hd,hM,hN,hm,hn⟩ := funded_split hf ht hD hu' h₁ h₂
  obtain ⟨q,hq⟩ := unit_controlled hn
  let R₁ := endData g F f i b u k true X Y M
  let R₂ := endData g F f i b u k false X' Y' N
  obtain ⟨h₃,h₄,h₅⟩ := end_valid hh hu hs hx hy hM hm
  obtain ⟨h₆,h₇,h₈⟩ := end_valid hh hu hs hx' hy' hN hq
  have hs' := Finset.union_subset (collar_slab α u k true) (collar_slab α u k false)
  have hxg : Growth α (growthCost E) (times R₁ R₂).ha := by
    change Growth _ _ (X*X')
    rw [← he]; exact (hat_local R.first).2.1
  have hyg : Growth α (growthCost E) (times R₁ R₂).hb := by
    change Growth _ _ (Y*Y')
    rw [← he']; exact (hat_local R.second).2.1
  obtain ⟨P,V,W,hP,hform⟩ := realize hs hh hr hH ha hb h₃ h₆ h₄ h₇
    (clean_place g f i b u k true hM hs') (clean_place g f i b u k false hN hs')
    hx.growth hy.growth hxg hyg h₅ h₈
  have heq : refOf a P (trialOf R) (auxOf R) D =
      pairedState a P (blockG F s*(times R₁ R₂).ga) (blockG F t*(times R₁ R₂).gb)
        (times R₁ R₂).ha (times R₁ R₂).hb (times R₁ R₂).clean := by
    obtain ⟨hv,hw⟩ := two_centers g F f i b u k X Y M X' Y' N
    change pairedState a P (zoneG F α u k (TwoD.J.shorter h u) a)
      (zoneG F α u k false (sector g i b)*middleG g F i) R.HA R.HB (R.M*D) = _
    dsimp only [a,α]
    rw [hv,hw,he,he',hd]
    rfl
  rw [band_eq hh hu' hk]
  have hm' : s ⊆ TwoD.J.middle α u k (TwoD.J.shorter h u) := ribbon_middle ..
  refine ⟨_,isolate F s t,V,W,refOf a P (trialOf R) (auxOf R) D,_,_,_,?_,?_,
    expose hh hu hu' (situated R) (recipe_sectors R) hp ha hb hm' hP⟩
  · rw [heq]; exact hform
  · obtain ⟨h₁,h₂,h₃,h₄⟩ := trial_supports (situated R) ha hm' hp
    exact fun _ _ hl hu _ ht => pair_tests hP h₁ h₂ h₃ h₄ a hl hu ht

end TwoD.X
