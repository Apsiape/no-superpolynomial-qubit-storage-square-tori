import LaneD.GateRates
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
variable {B : Bounds} {a R : ℝ} {ρ : Op (Config e × κ)}

theorem gate_state (hs : Sheet d₀ r J z F) (hb : Bounded B β F) (hβ : 0 < β)
    (hf : Thin g (scaled F β) (thinRate r (β*J) z a)) (hh : 0 < h) (hr : ⌈r⌉₊ ≤ h)
    (hl : 161*h ≤ L) (hv : volume L ≤ exp h)
    (hr1 : (161:ℝ) ≤ R) (hr2 : (gateCount r z:ℝ) ≤ R) (ha : 0 ≤ a)
    (hw : wall (shortTime B) (cutMass B (gateCount r z*h)) ≤ exp (a*h))
    (hp : GoodPatches R h 6 (shortTime B) B β F ρ) (hρ : ρ.PosDef) (ht : trace ρ = 1) :
    let D := scaled F β
    let b := sectors g e D
    FrameState g (X.frame (raw g b F β)) (X.basis g D b) (14*exp (-(h:ℝ))) ρ := by
  intro D b
  have hq : 0 ≤ gateRate a := by unfold gateRate; positivity
  have hc : gateRate a+2 ≤ thinRate r (β*J) z a := by
    unfold thinRate
    linarith [X.rate_nn r (β*J) z]
  have hm := gate_match hs hb hβ hf hh hr hl hr1 hr2 hq ha (by unfold thinRate;linarith) hw
  obtain ⟨he,he'⟩ := gate_loss ha ((nodes_le g hh).trans hv) hh (wall_pos ..).le hw
  let w := gateParts g D b
  let l : List (Torus n) := Finset.univ.toList
  obtain ⟨Z,hz,hZ,hd⟩ := free_exterior w hb (shortTime_pos B).le (min_le_right ..)
    (exp_pos _).le hρ ht hp hm (block_sep hh g) (Finset.nodup_toList _)
    (fun i => Finset.mem_toList.mpr (Finset.mem_univ i)) he
  have hwt : weights w l = frameProd (X.frame (raw g b F β)) := gate_weights g b F β
  rw [hwt] at hZ hd
  refine ⟨Z,hz,hZ,within_mono (within_add (turn_distance (X.basis g D b).property
    (rotations_unit w l) (basis_close hf hh hq hv hc b) ⟨hρ.posSemidef,ht⟩) ?_) he'⟩
  rw [turn_adj]
  exact hd

end TwoD.D
