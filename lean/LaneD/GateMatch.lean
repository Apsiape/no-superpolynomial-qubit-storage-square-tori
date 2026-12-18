import LaneD.Gates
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

open Real
variable {B : Bounds} {a R : ℝ}

theorem pair_close (hs : Sheet d₀ r J z F) (hβ : 0 < β)
    (hf : Thin g (scaled F β) C) (hh : 0 < h) (hq : 0 ≤ q) (ha : 0 ≤ a)
    (hc : q+a+3*flowRate r (β*J) z+1 ≤ C) (i : Torus n)
    (hw : ‖cutF β F (polarMask g F i) (edgeMask g F i)‖ ≤ exp (a*h)) :
    let D := scaled F β
    let b := sectors g e D
    ‖pairU β F (polarMask g F i) (edgeMask g F i) - junctionU g D b i‖ ≤ exp (-q*h) ∧
    ‖pairF β F (polarMask g F i) (edgeMask g F i) - entire g D b i‖ ≤ exp (-q*h) := by
  intro D b
  obtain ⟨h₁,h₂⟩ := polar_cuts g F β i
  obtain ⟨h₃,h₄⟩ := edge_cuts g F β i
  constructor
  · rw [pairU,h₃,h₁,junctionU]
    change ‖_ * angularU g D b i - _ * angularU g D b i‖ ≤ _
    rw [← sub_mul]
    have hu : angularU g D b i ∈ unitary _ := spin_unitary (b.herm i) (angular_herm g D b i)
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (unitary_bound hu)).trans
      (bar_close hf hh hq (by linarith [X.rate_nn r (β*J) z]) i))
  rw [pairF,h₄,entire,← show cutF β F (polarMask g F i) (edgeMask g F i) = angularF g D b i from h₂,
    ← mul_sub]
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul hw (filter_close (scale_sheet hs hβ) hf hh (add_nonneg hq ha) hc i)
    (norm_nonneg _) (exp_pos _).le).trans_eq
  rw [← exp_add]
  congr 1
  ring

theorem gate_match (hs : Sheet d₀ r J z F) (hb : Bounded B β F) (hβ : 0 < β)
    (hf : Thin g (scaled F β) C) (hh : 0 < h) (hr : ⌈r⌉₊ ≤ h)
    (hl : 161*h ≤ L) (hr1 : (161:ℝ) ≤ R) (hr2 : (gateCount r z:ℝ) ≤ R)
    (hq : 0 ≤ q) (ha : 0 ≤ a) (hc : q+a+3*flowRate r (β*J) z+1 ≤ C)
    (hw : wall (shortTime B) (cutMass B (gateCount r z*h)) ≤ exp (a*h))
    (i : Torus n) : MatchesPanel
      (gateParts g (scaled F β) (sectors g e (scaled F β)) i) F β R h (exp (-q*h)) (gateCount r z*h) := by
  obtain ⟨o,ho⟩ := gate_cover hh hl g i
  have hm := gate_count hs hh hr g i
  have ht := pull_cuts g F i
  have hs' := (shortTime_pos B).le
  have hw' := (restoration hb ht hs' (min_le_right ..)).norm
  refine ⟨pullSet g F i,polarMask g F i,edgeMask g F i,o,161*h,ht,
    mask_divides _ _ (p := stays g i) (fun _ => stays_in),hl,ho,?_,?_,hm,
    factor_half (polar_base g F β i) ((sectors g e (scaled F β)).supp i) (out_base_local ..),
    pair_close hs hβ hf hh hq ha hc i (hw'.trans (le_trans ?_ hw))⟩
  · apply (Nat.cast_le.mpr hm).trans
    rw [Nat.cast_mul]
    gcongr
  · rw [Nat.cast_mul,Nat.cast_ofNat]
    gcongr
  · apply wall_mono hs' (cutMass_nn ..)
    have := zero_le_one.trans B.hJ
    unfold cutMass
    gcongr

end TwoD.D
