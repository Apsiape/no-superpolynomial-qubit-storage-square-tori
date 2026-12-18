import LaneD.CoastUniform
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

variable {τ : Type} [Fintype τ] [DecidableEq τ]
variable {L h k n m d₀ z : ℕ} {e : Sites (Torus L)} {s : Finset (Torus L)}
  {r J β : ℝ} {F : Interaction e}
variable {b : CoastParams} {p : Coast s b.span ⌈b.range⌉₊ h k}
  {q : Config e ≃ (ι × κ)} {P Y : Op ι} {W : Op (ι × κ)}

variable {w R α y : ℝ} {B : Bounds} {ρ : Op (Config e × τ)}

variable {U : Matrix.unitaryGroup (Config e) ℂ} {δ ε : ℝ} {ω : Op (Config e × τ)}

open Real
open TwoD.J

def splitError (d₀ L h : ℕ) (α γ δ ε : ℝ) :=
  TwoD.J.volume L * ((d₀:ℝ)^2 * (2*δ)) +
    (ε + TwoD.J.volume L * (8*exp (-α*h) + 5*exp (-γ*h))) +
    2*(TwoD.J.volume L * junctionLoss h)

def FrameState (g : Mesh L n h) (f : TwoD.J.Frame e n)
    (U : Matrix.unitaryGroup (Config e) ℂ) (ε : ℝ) (ρ : Op (Config e × τ)) :=
  ∃ Z : Op (Config e × τ), (∀ i, TwoD.D.Outside (d := e) (vertex g i) Z) ∧
    IsState (amp Z (liftR τ (frameProd f))) ∧
    Within ε (turnRef (U : Alg e)ᴴ ρ) (amp Z (liftR τ (frameProd f)))

theorem state_split {g : Mesh L n h} {f : TwoD.J.Frame e n}
    {C A D H Q q γ : ℝ} {W : Alg e}
    (hf : Sheet d₀ r J z F) (hb : Bounded B β F)
    (hl : coastFit islandCap*h ≤ L)
    (hr : (coastWidth (coastD d₀ r J z β):ℝ) ≤ R)
    (hi : IslandsReady (coastD d₀ r J z β) γ h)
    (hp : GoodPatches R h α (shortTime B) B β F ρ) (hv : ρ.PosDef) (ht : trace ρ = 1)
    (hα : 0 < α) (hh : 0 < h) (hj : JunctionReady h A D Q q)
    (he : Exterior g W f C) (hu : IsUnit f.K)
    (hc : LocalCuts g f (junctionWidth h) A D H (correctionErr Q q (junctionWidth h)))
    (hx : FrameState g f U ε ρ) (hrot : rotatingTests U h δ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    CanSplit (splitError d₀ L h α γ δ ε) ρ := by
  have hmaps := uniform_pattern hf hb hl hr hi hp hv ht hα
  obtain ⟨Z,hz,hZ,hd⟩ := hx
  obtain ⟨P,hP⟩ := junction_records he hu hj hc hz
  have hm := patterns_repair hrot (fun x => (hf.1 x).1) hδ hmaps hZ hd
  exact split_records hP hZ ⟨hv.posSemidef,ht⟩ hh (by unfold TwoD.J.volume; positivity) hm

end TwoD.D
