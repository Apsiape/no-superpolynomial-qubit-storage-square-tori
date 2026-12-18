import LaneB.BandGram
import LaneB.Driver
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J : ℝ}

def bandTol (c ε M v q R : ℝ) :=
  smearError 0 (shortErr ε (192*Real.sqrt (diskError c))) (M+1) v q R

theorem bandTol_nn {c ε M v q R : ℝ} (hc : 0 < c) (he : 0 ≤ ε) (hm : 0 ≤ M) :
    0 ≤ bandTol c ε M v q R := by
  have hd := diskError_pos hc
  apply smearError_nn _ (by positivity)
  unfold shortErr
  positivity

theorem lift_zGram (A : Op ι) : liftR κ (zGram A) = zGram (liftR κ A) := by
  rw [zGram,lift_mul,lift_adj,zGram]

theorem channel_band {h k : Interaction e} (hh : Sheet d₀ r J z h)
    (hk : Sheet d₀ r J z k) {Y T P : Alg e} {W : Op (Config e × κ)}
    (ht : T.IsHermitian) (hy : IsUnit Y) (hw : IsUnit W) (hl : IsUnit P)
    (hY : Y.IsHermitian) (hW : W.IsHermitian) (hp : trOut (W*Wᴴ) = Y*Yᴴ)
    (hL : Commute (liftR κ P) (linkRec (boltz (1/2) (energy k)) Y W))
    {w : Torus L → ℝ} (hw' : ∀ x, 0 ≤ w x) {j : Torus L → ℕ}
    (hs : SeparatedColumn w j e (shortRec (boltz (1/2) (energy k)) Y W))
    {c ε q p R M u : ℝ} (hc : 0 < c) (hc' : 2*diskCost*c ≤ 1)
    (he : 0 ≤ ε) (hq : 0 ≤ q) (hp' : 0 ≤ p) (hm : 0 ≤ M) (hu : 0 ≤ u)
    (hb : PolarTests (energy k) T Y W c)
    (ha : TruncatedTests (energy h) (energy k) T Y W (liftR κ P) R ε)
    (hf : LongTests (energy h) (energy k) Y W (liftR κ P) R M u)
    (hd : bandTol c ε M u q R < 1)
    {v C M' u' g : ℝ} {n : ℕ} (hv : 0 ≤ v) (hC : 0 ≤ C) (hm' : 0 ≤ M')
    (da : Driven w (energy h) v) (db : Driven w (energy k) v)
    (dh : Driven w (zLog (dressed (energy k) Y)) v)
    (hV : FreeAt w (zPolar (dressed (energy k) Y)))
    (hn : modSpeed (energy h) (energy k) (zLog (dressed (energy k) Y)) v + 1 ≤ 2^n)
    (hr : ∀ E, ‖similarity P E‖ ≤ C*gauge w E)
    (hg : EchoGrowth (energy h) (energy k) Y P M' u')
    (hg' : (2+gramTol c ε q R)*gramTol c ε q R + collarSum e w j d₀ r J z p ≤ g)
    (hsmall : (splitCost n v)^2*g ≤ 1/32) (hsmall' : 3*(relativeCost M' C u' v*(2*g)) ≤ 1) :
    let G := boltz (1/2) (energy h)
    let a := 3*(relativeCost M' C u' v*(2*g))
    let b := 3*bandTol c ε M u q R
    ∃ R : Channel (Config e) (Config e × κ), Close (a+b+a*b)
      (R.act (zGram (G*(Y*P)))) (zGram (liftR κ G * (W*liftR κ P))) := by
  have h1 := energy_hermitian h
  have h2 := energy_hermitian k
  have hx := (band_gram hh hk ht hy hw hY hW hp hw' hs hc hc' he hq hp' hb ha).trans hg'
  have h3 := (band_recovery h1 h2 ht hy hw (lift_unit hl) hY hW hp hL hc hc'
    he hm hu hq hb ha hf hd).2
  have h4 : 0 ≤ 3*bandTol c ε M u q R :=
    mul_nonneg (by norm_num) (bandTol_nn hc he hm)
  refine tp_modular hw' h1 h2 hy hl hv hC hm' da db dh hV hn hr hg hx hsmall hsmall'
    (posSemidef_self_mul_conjTranspose _).nonneg h4 ?_
  rw [lift_zGram,lift_mul,lift_mul]
  exact h3


end TwoD.B
