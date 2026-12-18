import LaneB.Lift
import LaneB.WeightOrder
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def TruncatedTests (A B J : Op ι) (Y : Op ι) (W L : Op (ι × κ)) (R e : ℝ) :=
  ∀ t : ℝ, |t| ≤ R →
    ‖distortion (W*L) (liftR κ (echo A B t))‖ ≤ e ∧
    ‖distortion (liftR κ Y * L) (liftR κ (echo B A t))‖ ≤ e ∧
    ∃ Z ∈ unitary (Op ι), ‖echo A B t-Z‖ ≤ e ∧
      Commute (liftR κ Z) (linkRec (boltz (1/2) J) Y W) ∧
      Commute (liftR κ Z) (shortRec (boltz (1/2) J) Y W)

def LongTests (A B Y : Op ι) (W L : Op (ι × κ)) (R M v : ℝ) :=
  ∀ t : ℝ, R ≤ |t| →
    ‖similarity (W*L) (liftR κ (echo A B t))‖ *
    ‖similarity (liftR κ Y * L) (liftR κ (echo B A t))‖ ≤ M * Real.exp (v*|t|)

theorem band_recovery {A B J Y : Op ι} {W L : Op (ι × κ)}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hj : J.IsHermitian)
    (hy : IsUnit Y) (hw : IsUnit W) (hl : IsUnit L)
    (hY : Y.IsHermitian) (hW : W.IsHermitian) (hp : trOut (W*Wᴴ) = Y*Yᴴ)
    (hL : Commute L (linkRec (boltz (1/2) B) Y W))
    {c e M v R q : ℝ} (hc : 0 < c) (hc' : 2*diskCost*c ≤ 1)
    (he : 0 ≤ e) (hm : 0 ≤ M) (hv : 0 ≤ v) (hq : 0 ≤ q)
    (ht : PolarTests B J Y W c)
    (hs : TruncatedTests A B J Y W L R e) (hf : LongTests A B Y W L R M v)
    (hd : smearError 0 (shortErr e (192*Real.sqrt (diskError c))) (M+1) v q R < 1) :
    let G := liftR κ (boltz (1/2) A)
    let C := smoothRec A B (priorRec (boltz (1/2) B) Y W)
    let b := 192 * Real.sqrt (diskError c)
    let δ := smearError (1/2) (2*e+2*b) 2 0 q R
    let η := smearError 0 (shortErr e b) (M+1) v q R
    Close ((2+δ)*δ) (trOut (Cᴴ*C)) 1 ∧
      Close (3*η) (amp C (zGram (G*(liftR κ Y * L)))) (zGram (G*(W*L))) := by
  have hp' : trOut (Wᴴ*W) = Yᴴ*Y := by
    simpa only [hW.eq,hY.eq] using hp
  obtain ⟨hb1,hb2⟩ := polar_changes hb hj hy hw hY hW hp' hc hc' ht
  constructor
  · apply smooth_gram ha hb hy hw hp he hb1 hq
    intro t h
    obtain ⟨_,_,Z,hZ,h1,_,h2⟩ := hs t h
    exact ⟨Z,hZ,h1,h2⟩
  · refine smooth_weight ha hb hy hw hl hL he hb2 hm hv hq ?_ hf hd
    intro t h
    obtain ⟨h1,h2,Z,hZ,h3,h4,_⟩ := hs t h
    exact ⟨h1,h2,Z,hZ,h3,h4⟩

end TwoD.B
