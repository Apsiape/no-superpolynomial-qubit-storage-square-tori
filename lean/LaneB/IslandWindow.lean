import LaneB.BandWindow
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [Fintype τ] [DecidableEq τ]
theorem island_windows {A B T Y : Op ι} {P : Op (τ × ι)} {W : Op (ι × κ)}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (ht : T.IsHermitian)
    (hy : IsUnit Y) (hw : IsUnit W) (hl : IsUnit P)
    (hY : Y.IsHermitian) (hW : W.IsHermitian) (hp : trOut (W*Wᴴ) = Y*Yᴴ)
    (hL : Commute (liftR κ P) (outerLink τ (boltz (1/2) B) Y W))
    (hwP : Commute (surround τ W) (liftR κ P)) (hyP : Commute (external τ Y) P)
    {c a q R M : ℝ} (hc : 0 < c) (hc' : 2*diskCost*c ≤ 1) (ha' : 0 ≤ a)
    (hR : 0 ≤ R) (hq : 0 ≤ q) (hm : 0 ≤ M) (hp' : PolarTests B T Y W c)
    (h₁ : EchoWindow A B (bothSides τ κ) (surround τ W*liftR κ P) a R M)
    (h₂ : EchoWindow B A (bothSides τ κ) (liftR κ (external τ Y)*liftR κ P) a R M)
    (h₃ : LocalTrunc A B T Y W a R)
    (hd : bandTol c (a*R) (Real.exp (2*M)) (2*M) q R < 1) :
    let G := external τ (boltz (1/2) A)
    let Z := zGram (liftR κ G * (surround τ W*liftR κ P))
    let C := smoothRec A B (priorRec (boltz (1/2) B) Y W)
    let δ := gramTol c (a*R) q R
    Close ((2+δ)*δ) (trOut (Cᴴ*C)) 1 ∧
      Close (3*bandTol c (a*R) (Real.exp (2*M)) (2*M) q R)
        (amp (surround τ C) (liftR κ (trOut Z))) Z := by
  have h3 : trOut (Wᴴ*W) = Yᴴ*Y := by simpa only [hW.eq,hY.eq] using hp
  obtain ⟨hc1,hc2⟩ := polar_changes hb ht hy hw hY hW h3 hc hc' hp'
  obtain ⟨h1,h2⟩ := window_near ha' h₁ h₂ h₃
  dsimp only
  constructor
  · exact smooth_gram ha hb hy hw hp (mul_nonneg ha' hR) hc1 hq h2
  · rw [register_trace hp hwP hyP,lift_zGram,lift_mul,lift_mul]
    exact outer_weight ha hb hy hw (lift_unit hl) hL (mul_nonneg ha' hR) hc2
      (Real.exp_pos _).le (by positivity) hq h1 (window_far h₁ h₂) hd


end TwoD.B
