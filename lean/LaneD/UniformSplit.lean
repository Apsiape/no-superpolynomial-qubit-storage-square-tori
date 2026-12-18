import LaneD.JunctionMesh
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
def splitCost (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β γ : ℝ) (L h : ℕ) :=
  splitError d₀ L h 6 γ (testCost d₀ r (β*J) z * exp (-(h:ℝ))) (14*exp (-(h:ℝ)))

def SplitReady (B : Bounds) (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β R γ : ℝ) (k h : ℕ) : Prop :=
  ∀ {L : ℕ}, k*h ≤ L → volume L ≤ exp h →
  ∀ {e : Sites (Torus L)} {F : Interaction e}, Sheet d₀ r J z F → Bounded B β F →
  ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {ρ : Op (Config e × κ)}, ρ.PosDef → trace ρ = 1 →
  GoodPatches R h 6 (shortTime B) B β F ρ → CanSplit (splitCost d₀ r J z β γ L h) ρ

theorem uniform_split (B : Bounds) (d₀ : ℕ) (r J : ℝ) (z : ℕ) (hβ : 0 < β) :
    ∃ (R γ : ℝ) (k : ℕ), 0 ≤ R ∧ 0 < γ ∧ ∀ᶠ h in atTop, SplitReady B d₀ r J z β R γ k h := by
  obtain ⟨k,hk⟩ := mesh_ready d₀ r J z hβ
  obtain ⟨γ,hγ,hI⟩ := islands_ready (coastD d₀ r J z β)
  obtain ⟨a,ha,hw⟩ := wall_rate B (gateCount r z)
  let R : ℝ := 161 + gateCount r z + coastWidth (coastD d₀ r J z β)
  have hr : (161:ℝ) ≤ R := by
    unfold R; linarith [Nat.cast_nonneg (α:=ℝ) (gateCount r z),
      Nat.cast_nonneg (α:=ℝ) (coastWidth (coastD d₀ r J z β))]
  have hr' : (gateCount r z:ℝ) ≤ R := by
    unfold R; linarith [Nat.cast_nonneg (α:=ℝ) (coastWidth (coastD d₀ r J z β))]
  have hr'' : (coastWidth (coastD d₀ r J z β):ℝ) ≤ R := by
    unfold R; linarith [Nat.cast_nonneg (α:=ℝ) (gateCount r z)]
  have ht : 0 ≤ thinRate r (β*J) z a := by
    have := X.rate_nn r (β*J) z
    unfold thinRate gateRate
    positivity
  refine ⟨R,γ,k+161+coastFit TwoD.J.islandCap,by linarith,hγ,?_⟩
  filter_upwards [hk,hI,thin_ready d₀ r (β*J) z ht,eventually_ge_atTop (⌈r⌉₊+1)]
    with h hM hi hthin hh
  intro L hl hv e F hs hb κ _ _ ρ hρ ht hp
  rw [Nat.add_mul,Nat.add_mul] at hl
  obtain ⟨n,g,A,D,H,Q,q,hj,hc⟩ := hM L (by omega) e F hs
  have hh' : 0 < h := by omega
  have hR : ⌈r⌉₊ ≤ h := by omega
  let s := sectors g e (scaled F β)
  obtain ⟨he,hu⟩ := raw_frame (exact_frame g s hs hβ hh' hR) (raw_unit g s F β)
  have hx := gate_state hs hb hβ (hthin (scale_sheet hs hβ) hv g) hh' hR (by omega)
    hv hr hr' ha (hw h hh') hp hρ ht
  exact state_split hs hb (by omega) hr'' hi hp hρ ht (by norm_num) hh' hj he hu hc hx
    (rotating (scale_sheet hs hβ) hh' hR (sector_angular g _))
    (mul_nonneg X.testCost_nn (exp_pos _).le) (by positivity)

end TwoD.D
