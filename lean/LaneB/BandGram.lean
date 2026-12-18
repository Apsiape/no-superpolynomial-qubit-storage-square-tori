import LaneB.TPRecovery
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J : ℝ}

def gramTol (c ε q R : ℝ) :=
  smearError (1/2) (2*ε+2*(192*Real.sqrt (diskError c))) 2 0 q R

theorem band_gram {h k : Interaction e} (hh : Sheet d₀ r J z h)
    (hk : Sheet d₀ r J z k) {Y T : Alg e} {W D : Op (Config e × κ)}
    (ht : T.IsHermitian) (hy : IsUnit Y) (hw : IsUnit W) (hY : Y.IsHermitian)
    (hW : W.IsHermitian) (hp : trOut (W*Wᴴ) = Y*Yᴴ)
    {w : Torus L → ℝ} (hw' : ∀ x, 0 ≤ w x) {j : Torus L → ℕ}
    (hs : SeparatedColumn w j e (shortRec (boltz (1/2) (energy k)) Y W))
    {c ε q p R : ℝ} (hc : 0 < c) (hc' : 2*diskCost*c ≤ 1)
    (he : 0 ≤ ε) (hq : 0 ≤ q) (hp' : 0 ≤ p)
    (hb : PolarTests (energy k) T Y W c)
    (ha : TruncatedTests (energy h) (energy k) T Y W D R ε) :
    let A := energy h
    let B := energy k
    let C := smoothRec A B (priorRec (boltz (1/2) B) Y W)
    let δ := gramTol c ε q R
    gauge w (gramError C) ≤ (2+δ)*δ + collarSum e w j d₀ r J z p := by
  have h1 := energy_hermitian h
  have h2 := energy_hermitian k
  have h3 : trOut (Wᴴ*W) = Yᴴ*Y := by simpa only [hW.eq,hY.eq] using hp
  have h4 := (polar_changes h2 ht hy hw hY hW h3 hc hc' hb).1
  have h5 := short_gram (boltz_pd h2 (1/2)).isUnit hy hw hp
  dsimp only
  rw [smooth_recovery h1 h2 hy hw]
  apply gram_gauge hh hk hp' hw' h5 hs
  apply orbit_column h1 h2 (column_one _ h5) he h4 hq
  intro t h
  obtain ⟨_,_,Z,hZ,h6,_,h7⟩ := ha t h
  exact ⟨Z,hZ,h6,h7⟩


end TwoD.B
