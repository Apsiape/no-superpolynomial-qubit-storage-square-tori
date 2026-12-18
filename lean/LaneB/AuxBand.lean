import LaneB.AuxAct
import LaneB.AuxOrder
import LaneB.ChannelBand
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [Fintype τ] [DecidableEq τ]

variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J : ℝ}

theorem inner_gram {h k : Interaction e} (hh : Sheet d₀ r J z h)
    (hk : Sheet d₀ r J z k) {Y T : Alg e} {W : Op (Config e × κ)}
    (ht : T.IsHermitian) (hy : IsUnit Y) (hw : IsUnit W) (hY : Y.IsHermitian)
    (hW : W.IsHermitian) (hp : trOut (W*Wᴴ) = Y*Yᴴ)
    {w : Torus L → ℝ} (hw' : ∀ x, 0 ≤ w x) {j : Torus L → ℕ}
    (hs : SeparatedColumn w j e (shortRec (boltz (1/2) (energy k)) Y W))
    {c ε q p R : ℝ} (hc : 0 < c) (hc' : 2*diskCost*c ≤ 1)
    (he : 0 ≤ ε) (hq : 0 ≤ q) (hp' : 0 ≤ p)
    (hb : PolarTests (energy k) T Y W c)
    (ha : ∀ t : ℝ, |t| ≤ R → ∃ Z ∈ unitary (Alg e), ‖echo (energy h) (energy k) t-Z‖ ≤ ε ∧
      Commute (liftR κ Z) (shortRec (boltz (1/2) T) Y W)) :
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
  exact ha

set_option maxHeartbeats 800000 in
theorem external_channel {h k : Interaction e} (hh : Sheet d₀ r J z h)
    (hk : Sheet d₀ r J z k) {Y T : Alg e} {P : Op (τ × Config e)} {W : Op (Config e × κ)}
    (ht : T.IsHermitian) (hy : IsUnit Y) (hw : IsUnit W) (hl : IsUnit P)
    (hY : Y.IsHermitian) (hW : W.IsHermitian) (hp : trOut (W*Wᴴ) = Y*Yᴴ)
    (hL : Commute (liftR κ P) (outerLink τ (boltz (1/2) (energy k)) Y W))
    {w : Torus L → ℝ} (hw' : ∀ x, 0 ≤ w x) {j : Torus L → ℕ}
    (hs : SeparatedColumn w j e (shortRec (boltz (1/2) (energy k)) Y W))
    {c ε q p R M u : ℝ} (hc : 0 < c) (hc' : 2*diskCost*c ≤ 1)
    (he : 0 ≤ ε) (hq : 0 ≤ q) (hp' : 0 ≤ p) (hm : 0 ≤ M) (hu : 0 ≤ u)
    (hb : PolarTests (energy k) T Y W c)
    (ha : ExternalNear (energy h) (energy k) Y W (liftR κ P) (linkRec (boltz (1/2) T) Y W) R ε)
    (hz : ∀ t : ℝ, |t| ≤ R → ∃ Z ∈ unitary (Alg e), ‖echo (energy h) (energy k) t-Z‖ ≤ ε ∧
      Commute (liftR κ Z) (shortRec (boltz (1/2) T) Y W))
    (hf : ExternalFar (energy h) (energy k) Y W (liftR κ P) R M u)
    (hd : bandTol c ε M u q R < 1)
    {v C M' u' g : ℝ} {n : ℕ} (hv : 0 ≤ v) (hC : 0 ≤ C) (hm' : 0 ≤ M')
    (da : Driven w (energy h) v) (db : Driven w (energy k) v)
    (dh : Driven w (zLog (dressed (energy k) Y)) v)
    (hV : FreeAt w (zPolar (dressed (energy k) Y)))
    (hn : modSpeed (energy h) (energy k) (zLog (dressed (energy k) Y)) v + 1 ≤ 2^n)
    (hr : ∀ E, ‖auxRelative P E‖ ≤ C*gauge w E)
    (hg : AuxGrowth (energy h) (energy k) Y P M' u')
    (hg' : (2+gramTol c ε q R)*gramTol c ε q R + collarSum e w j d₀ r J z p ≤ g)
    (hsmall : (splitCost n v)^2*g ≤ 1/32) (hsmall' : 3*(relativeCost M' C u' v*(2*g)) ≤ 1) :
    let G := external τ (boltz (1/2) (energy h))
    let a := 3*(relativeCost M' C u' v*(2*g))
    let b := 3*bandTol c ε M u q R
    ∃ R : Channel (Config e) (Config e × κ), Close (a+b+a*b)
      (unassoc (rightAct R (zGram (G*(external τ Y*P)))))
      (zGram (liftR κ G * (surround τ W*liftR κ P))) := by
  have h1 := energy_hermitian h
  have h2 := energy_hermitian k
  have hx := (inner_gram hh hk ht hy hw hY hW hp hw' hs hc hc' he hq hp' hb hz).trans hg'
  have h3 : trOut (Wᴴ*W) = Yᴴ*Y := by simpa only [hW.eq,hY.eq] using hp
  have h4 := (polar_changes h2 ht hy hw hY hW h3 hc hc' hb).2
  have h5 := outer_weight h1 h2 hy hw (lift_unit hl) hL he h4 hm hu hq ha hf hd
  have h6 : 0 ≤ 3*bandTol c ε M u q R :=
    mul_nonneg (by norm_num) (bandTol_nn hc he hm)
  have h7 : 0 ≤ relativeCost M' C u' v := by unfold relativeCost gaussFactor; positivity
  obtain ⟨F,hF,_,h8⟩ := correct_image hw'
    (outer_splitter hw' h1 h2 hy hl hv hC hm' da db dh hV hn hr hg)
    (splitCost_one _ _) h7 (gramError_herm _) hx hsmall
  rw [gramError,add_sub_cancel] at hF
  refine outer_corrected ((external_unit (boltz_pd h1 _).isUnit).mul ((external_unit hy).mul hl))
    (posSemidef_self_mul_conjTranspose _).nonneg h6 hF h8 hsmall' ?_
  rw [lift_zGram,lift_mul,lift_mul]
  exact h5

end TwoD.B
