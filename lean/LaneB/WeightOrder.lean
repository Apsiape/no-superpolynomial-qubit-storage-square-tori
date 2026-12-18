import LaneB.LoopOrder
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem commute_prior {L : Op (ι × κ)} (hl : IsUnit L) (W : Op (ι × κ)) (G Y : Op ι)
    (h : Commute L (linkRec G Y W)) :
    priorRec G Y W = W*L * linkRec G Y W * (liftR κ Y * L)⁻¹ := by
  rw [priorRec,Matrix.mul_inv_rev,← lift_inv,mul_assoc W L,h.eq,← mul_assoc,← mul_assoc,
    mul_assoc (W * _),inv_r hl,mul_one]

theorem smooth_weight {A B Y : Op ι} {W L : Op (ι × κ)}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hy : IsUnit Y) (hw : IsUnit W) (hl : IsUnit L)
    (hc : Commute L (linkRec (boltz (1/2) B) Y W))
    {V : Op (ι × κ)} {e b M v R q : ℝ} (he : 0 ≤ e)
    (hb' : ‖linkRec (boltz (1/2) B) Y W - V‖ ≤ b)
    (hm : 0 ≤ M) (hv : 0 ≤ v) (hq : 0 ≤ q)
    (hs : ∀ t : ℝ, |t| ≤ R →
      ‖distortion (W*L) (liftR κ (echo A B t))‖ ≤ e ∧
      ‖distortion (liftR κ Y * L) (liftR κ (echo B A t))‖ ≤ e ∧
      ∃ Z ∈ unitary (Op ι), ‖echo A B t-Z‖ ≤ e ∧ Commute (liftR κ Z) V)
    (ht : ∀ t : ℝ, R ≤ |t| →
      ‖similarity (W*L) (liftR κ (echo A B t))‖ *
      ‖similarity (liftR κ Y * L) (liftR κ (echo B A t))‖ ≤ M * Real.exp (v*|t|))
    (hd : smearError 0 (shortErr e b) (M+1) v q R < 1) :
    let G := liftR κ (boltz (1/2) A)
    let C := smoothRec A B (priorRec (boltz (1/2) B) Y W)
    let δ := smearError 0 (shortErr e b) (M+1) v q R
    Close (3*δ) (amp C (zGram (G*(liftR κ Y * L)))) (zGram (G*(W*L))) := by
  intro G C δ
  have hu := link_unit (boltz_pd hb (1/2)).isUnit hy hw
  have h := loop_distance ha hb (commute_prior hl W _ Y hc) hu he hb' hm hv hq hs ht
  have hi : IsUnit (G * (W*L)) := (lift_unit (boltz_pd ha _).isUnit).mul (hw.mul hl)
  have he' := relative_unit_close (X := C * (G*(liftR κ Y * L))) hi hu
    (by rw [← mul_assoc]; exact h) hd
  rw [amp,zGram,zGram]
  rw [conjTranspose_mul] at he'
  simp only [mul_assoc] at he' ⊢
  exact he'

end TwoD.B
