import LaneD.Entrance
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

theorem rotated_half {H K U V : Op ι} (hu : U ∈ unitary _)
    (hr : boltz (1/2) H = U * boltz (1/2) K * V) :
    zGram (rotate ⟨U,hu⟩ (boltz (1/2) H)) = zGram (boltz (1/2) K * V) := by
  rw [hr,mul_assoc]
  exact rotation_gram _ _

theorem representation {K H U V : Alg d} {P : Finset S} {δ : ℝ}
    (hu : U ∈ unitary _) (hr : boltz (1/2) H = U * boltz (1/2) K * V)
    {X Z : Op (Config d × κ)} (hx : hs X = 1) (hz : Outside (d := d) P Z)
    (he : hs (X - liftR κ U * (Z * liftR κ (boltz (1/2) K)) * liftR κ V) ≤ δ)
    (hd : δ < 1) :
    let D := zGram (rotate ⟨U,hu⟩ (boltz (1/2) H))
    ∃ E : Op (Config d × κ), Outside (d := d) P E ∧ IsState (amp E (liftR κ D)) ∧
      Within (4*δ) (amp (liftR κ U)ᴴ (X*Xᴴ)) (amp E (liftR κ D)) := by
  intro D
  obtain ⟨t,ht,ht'⟩ := normalize_near hx he hd
  let Y := t • (liftR κ U * (Z * liftR κ (boltz (1/2) K)) * liftR κ V)
  have hU := lift_unitary (κ := κ) hu
  have hY : hs ((liftR κ U)ᴴ * Y) = 1 :=
    (hs_unitary_left (⟨_,unitary_star hU⟩ : Matrix.unitaryGroup _ ℂ) Y).trans ht
  have hm : (liftR κ U)ᴴ * Y = (t • Z) * liftR κ (boltz (1/2) K * V) := by
    unfold Y
    rw [mul_smul_comm,← mul_assoc,← mul_assoc,
      show (liftR κ U)ᴴ * liftR κ U = 1 from hU.1,one_mul,lift_mul,smul_mul_assoc,mul_assoc]
  have hg : zGram ((liftR κ U)ᴴ * Y) = amp (t • Z) (liftR κ D) := by
    unfold D
    rw [rotated_half hu hr,hm,lift_zGram,zGram,amp,conjTranspose_mul]
    simp only [zGram,mul_assoc]
  refine ⟨t • Z,fun A ha => (hz A ha).smul_right t,?_⟩
  rw [← hg]
  exact ⟨amplitude_state hY,within_mono (undo_close hU hx ht ht') (by linarith)⟩

end TwoD.D
