import LaneD.RawFrame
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

open TwoD.J (junctionWidth correctionErr LocalCuts)
def gateFrame (g : Mesh L n h) (F : Interaction e) (β : ℝ) :=
  X.frame (raw g (sectors g e (scaled F β)) F β)

def MeshReady (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β : ℝ) (k h : ℕ) : Prop :=
  ∀ L : ℕ, k*h ≤ L → ∀ (e : Sites (Torus L)) (F : Interaction e), Sheet d₀ r J z F →
  ∃ (n : ℕ) (g : Mesh L n h) (A B H Q q : ℝ), JunctionReady h A B Q q ∧
    LocalCuts g (gateFrame g F β) (junctionWidth h) A B H (correctionErr Q q (junctionWidth h))

theorem mesh_ready (d₀ : ℕ) (r J : ℝ) (z : ℕ) (hβ : 0 < β) :
    ∃ k, ∀ᶠ h in atTop, MeshReady d₀ r J z β k h := by
  obtain ⟨n₀,h₀,hg⟩ := B.grid
  obtain ⟨H₀,hH₀,hc⟩ := X.correction_part B.correctionRecovery d₀ r J z β hβ
  obtain ⟨A,B,H,n₁,ha,hb,hh,hw⟩ := X.trials d₀ r (β*J) z H₀ hH₀
  obtain ⟨Q,q,hQ,hq,n₂,h₂⟩ := hc H hh
  refine ⟨n₀+n₁+n₂,?_⟩
  filter_upwards [hw,h₂,junction_ready ha hb hQ hq,eventually_ge_atTop h₀,
    eventually_ge_atTop (⌈r⌉₊+1)] with h ht hc hj hh₀ hr
  intro L hl e F hs
  rw [Nat.add_mul,Nat.add_mul] at hl
  obtain ⟨n,⟨g⟩⟩ := hg h hh₀ L (by omega)
  let D := scaled F β
  let s := sectors g e D
  let f := gateFrame g F β
  have he := exact_frame g s hs hβ (by omega) (by omega)
  have hwork : TrialWork g f (junctionWidth h) A B H := fun i =>
    ⟨boltz (1/2) (s.K i),entire g D s i,entire_unit g D s i,patch_factor g s F β i,
      ht L (by omega) n g e D (scale_sheet hs hβ) f rfl i⟩
  have hm := hc (by omega) L (by omega) n g e F hs f he.outside he.sep
  exact ⟨n,g,A,B,H,Q,q,hj,TwoD.B.localCuts (hH₀.trans hh) (finish_trials hwork hm)⟩

end TwoD.D
