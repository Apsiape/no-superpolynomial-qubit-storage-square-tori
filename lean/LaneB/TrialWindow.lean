import LaneB.BandWindow
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [Fintype τ] [DecidableEq τ]

variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J : ℝ}

set_option maxHeartbeats 950000 in
theorem trial_windows {h k : Interaction e} (hh : Sheet d₀ r J z h)
    (hk : Sheet d₀ r J z k) {Y T : Alg e} {P : Op (τ × Config e)} {W : Op (Config e × κ)}
    (ht : T.IsHermitian) (hy : IsUnit Y) (hw : IsUnit W) (hl : IsUnit P)
    (hY : Y.IsHermitian) (hW : W.IsHermitian) (hp : trOut (W*Wᴴ) = Y*Yᴴ)
    (hL : Commute (liftR κ P) (outerLink τ (boltz (1/2) (energy k)) Y W))
    {w : Torus L → ℝ} (hw' : ∀ x, 0 ≤ w x) {j : Torus L → ℕ}
    (hs : SeparatedColumn w j e (shortRec (boltz (1/2) (energy k)) Y W))
    (hwP : Commute (surround τ W) (liftR κ P)) (hyP : Commute (external τ Y) P)
    {c a q p R M : ℝ} (hc : 0 < c) (hc' : 2*diskCost*c ≤ 1) (ha : 0 ≤ a)
    (hR : 0 ≤ R) (hq : 0 ≤ q) (hm : 0 ≤ M) (hp' : 0 ≤ p) (he : a*R ≤ 1)
    (hb : PolarTests (energy k) T Y W c)
    (h₁ : EchoWindow (energy h) (energy k) (bothSides τ κ) (surround τ W*liftR κ P) a R M)
    (h₂ : EchoWindow (energy k) (energy h) (bothSides τ κ) (liftR κ (external τ Y)*liftR κ P) a R M)
    (h₃ : LocalTrunc (energy h) (energy k) T Y W a R)
    (h₄ : EchoWindow (energy h) (energy k) (external τ) (external τ Y*P) a R M)
    (h₅ : EchoWindow (energy k) (energy h) (external τ) (external τ Y*P) a R M)
    (hd : bandTol c (a*R) (Real.exp (2*M)) (2*M) q R < 1)
    {v C g : ℝ} {n : ℕ} (hv : 0 ≤ v) (hC : 1 ≤ C)
    (da : Driven w (energy h) v) (db : Driven w (energy k) v)
    (dh : Driven w (zLog (dressed (energy k) Y)) v)
    (hV : FreeAt w (zPolar (dressed (energy k) Y)))
    (hn : modSpeed (energy h) (energy k) (zLog (dressed (energy k) Y)) v + 1 ≤ 2^n)
    {F : Finset (Torus L)} (hr : OuterRestore w F P C)
    (hf : ∀ E : Alg e, Supported e Fᶜ E → Commute (external τ E) P)
    (hg : (2+gramTol c (a*R) q R)*gramTol c (a*R) q R + collarSum e w j d₀ r J z p ≤ g)
    (hsmall : (splitCost n v)^2*g ≤ 1/32)
    (hs' : 3*(relativeCost (4*Real.exp (2*M)) C (2*M) v*(2*g)) ≤ 1) :
    let G := external τ (boltz (1/2) (energy h))
    let Z := zGram (liftR κ G * (surround τ W*liftR κ P))
    let x := 3*(relativeCost (4*Real.exp (2*M)) C (2*M) v*(2*g))
    let y := 3*bandTol c (a*R) (Real.exp (2*M)) (2*M) q R
    ∃ Q : Channel (Config e) (Config e × κ), Close (x+y+x*y) (marginalRecover Q Z) Z := by
  obtain ⟨h1,h2⟩ := window_near ha h₁ h₂ h₃
  have h3 := window_growth (energy_hermitian h) (energy_hermitian k) ha he hm h₄ h₅
  obtain ⟨Q,hQ⟩ := external_channel hh hk ht hy hw hl hY hW hp hL hw' hs hc hc'
    (mul_nonneg ha hR) hq hp' (Real.exp_pos _).le (by positivity) hb h1 h2 (window_far h₁ h₂)
    hd hv (zero_le_one.trans hC) (by positivity) da db dh hV hn
    (outer_restore_collar hw' hl hC hr hf) h3 hg hsmall hs'
  exact ⟨Q,marginal_close hp hwP hyP hQ⟩


end TwoD.B
