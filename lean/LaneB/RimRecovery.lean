import LaneB.RimPolar
import LaneB.RimState
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

def ringRec (A B Y : Op ι) (W : Op (ι × κ)) :=
  smoothRec A B (priorRec (boltz (1/2) B) Y W)

theorem rim_trace (A P Y : Op ι) (W : Op (ι × κ))
    (hp : trOut (W*Wᴴ) = Y*Yᴴ) (hw : Commute W (liftR κ P)) (he : Commute Y P) :
    trOut (rimState A P W) = zGram (boltz (1/2) A * (Y*P)) := by
  rw [rimState,hw.eq,← mul_assoc,← lift_mul,column_marginal,hp,he.eq,← mul_assoc]
  simp only [zGram,conjTranspose_mul,mul_assoc]

theorem insert_prior {G Y P : Op ι} {W : Op (ι × κ)} (hl : IsUnit P)
    (h : Commute (liftR κ P) (linkRec G Y W)) :
    priorRec G Y W = W*liftR κ P * linkRec G Y W * (liftR κ Y * liftR κ P)⁻¹ := by
  rw [priorRec,Matrix.mul_inv_rev,← lift_inv Y,mul_assoc W (liftR κ P),h.eq,← mul_assoc,← mul_assoc,
    mul_assoc (W * _),inv_r (lift_unit hl),mul_one]

set_option maxHeartbeats 700000 in
theorem rim_recovery {A B T Y P : Op ι} {W : Op (ι × κ)}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (ht : T.IsHermitian)
    (hy : Y.PosDef) (hw : W.PosDef) (hl : IsUnit P) (hp : trOut (W*Wᴴ) = Y*Yᴴ)
    (hL : Commute (liftR κ P) (linkRec (boltz (1/2) B) Y W))
    (hwP : Commute (liftR κ P) W) (hyP : Commute P Y)
    {c a R M : ℝ} (hc : 0 < c) (hc' : 2*diskCost*c ≤ 1) (ha' : 0 ≤ a)
    (hR : 0 ≤ R) (hm : 0 ≤ M) (hp' : PolarTests B T Y W c)
    (h₁ : EchoWindow A B (liftC κ) (W*liftR κ P) a R M)
    (h₂ : EchoWindow B A (liftC κ) (liftR κ Y*liftR κ P) a R M)
    (h₃ : LocalTrunc A B T Y W a R)
    (hd : bandTol c (a*R) (Real.exp (2*M)) (2*M) 1 R < 1) :
    let Z := rimState A P W
    let C := ringRec A B Y W
    let δ := gramTol c (a*R) 1 R
    Close ((2+δ)*δ) (trOut (Cᴴ*C)) 1 ∧
      Close (3*bandTol c (a*R) (Real.exp (2*M)) (2*M) 1 R)
        (amp C (liftR κ (trOut Z))) Z := by
  have h3 : trOut (Wᴴ*W) = Yᴴ*Y := by
    simpa only [hw.isHermitian.eq,hy.isHermitian.eq] using hp
  obtain ⟨hs,hr⟩ := polar_changes hb ht hy.isUnit hw.isUnit hy.isHermitian hw.isHermitian h3 hc hc' hp'
  have he := mul_nonneg ha' hR
  intro Z C δ
  constructor
  · refine smooth_gram ha hb hy.isUnit hw.isUnit hp he hs zero_le_one ?_
    intro t ht'
    obtain ⟨U,hu,h,_,hh⟩ := h₃ t ht'
    exact ⟨U,hu,h.trans (mul_le_mul_of_nonneg_left ht' ha'),hh⟩
  have hu := link_unit (boltz_pd hb (1/2)).isUnit hy.isUnit hw.isUnit
  have hf := loop_distance ha hb (insert_prior hl hL) hu he hr (Real.exp_pos (2*M)).le
    (show 0 ≤ 2*M by positivity) zero_le_one (R := R) (by
      intro t ht'
      have hn := mul_le_mul_of_nonneg_left ht' ha'
      obtain ⟨U,hU,h,hh,_⟩ := h₃ t ht'
      exact ⟨(h₁.1 t ht').trans hn,(h₂.1 t ht').trans hn,U,hU,h.trans hn,hh⟩) (by
      intro t ht'
      apply (mul_le_mul (h₁.2 t ht') (h₂.2 t ht') (norm_nonneg _) (Real.exp_pos _).le).trans_eq
      rw [← Real.exp_add,← Real.exp_add]
      congr 1
      ring)
  let G := liftR κ (boltz (1/2) A)
  have hi : IsUnit (G * (W*liftR κ P)) :=
    (lift_unit (boltz_pd ha _).isUnit).mul (hw.isUnit.mul (lift_unit hl))
  have he' := relative_unit_close (X := C * (G*(liftR κ Y*liftR κ P))) hi hu
    (by rw [← mul_assoc]; exact hf) hd
  unfold Z
  rw [rim_trace A P Y W hp hwP.symm hyP.symm,lift_zGram,lift_mul,lift_mul]
  rw [conjTranspose_mul] at he'
  simp only [amp,zGram,rimState,G,mul_assoc] at he' ⊢
  exact he'

end TwoD.B

