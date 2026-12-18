import LaneD.TensorTest
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B

theorem ce_shift (K : Op ι) (r : ℝ) (z : ℂ) :
    ce (r • 1 + K) z = Complex.exp (z*r) • ce K z := by
  have hc : Commute (r • (1:Op ι)) K := (Commute.one_left _).smul_left _
  rw [ce,smul_add,Matrix.exp_add_of_commute _ _ ((hc.smul_left _).smul_right _),
    ← Complex.coe_smul,smul_smul,← Algebra.algebraMap_eq_smul_one,
    ← NormedSpace.algebraMap_exp_comm,Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc,one_mul,Complex.exp_eq_exp_ℂ]
  rfl

theorem move_shift (K X : Op ι) (r : ℝ) (z : ℂ) :
    move (r • 1 + K) z X = move K z X := by
  rw [move,ce_shift,ce_shift,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,
    ← Complex.exp_add,neg_mul,add_neg_cancel,Complex.exp_zero,one_smul]; rfl

theorem thermal_move [Nonempty ι] {K : Op ι} (hk : K.IsHermitian) (X : Op ι) (z : ℂ) :
    powM (gibbs 1 K) z * X * powM (gibbs 1 K) (-z) = move K (-z) X := by
  change move (CFC.log (gibbs 1 K)) z X = _
  rw [log_gibbs hk,move_shift,move_scaled]
  simp

theorem thermal_err [Nonempty ι] {K : Op ι} (hk : K.IsHermitian) (X : Op ι) (z : ℂ) :
    powerError K (gibbs 1 K) X z = 0 := by
  rw [powerError,err,← neg_neg z,← thermal_move hk X (-z),neg_neg,mul_assoc,
    ← mul_assoc _ (powM _ (-z)),← mul_assoc,← powM_add,add_neg_cancel,powM_zero,one_mul,sub_self]

theorem weighted_err [Nonempty ι] {K : Op ι} (hk : K.IsHermitian) (ρ X : Op ι) (z : ℂ) :
    powM (gibbs 1 K) (z/2) * bracket X (kmsTest (gibbs 1 K) ρ z) *
        powM (gibbs 1 K) (z/2) =
      powerError K ρ (move K (-z/2) X) z := by
  have e (u : ℂ) : powM (gibbs 1 K) u * powM (gibbs 1 K) (-u) = 1 := by
    rw [← powM_add,add_neg_cancel,powM_zero]
  rw [powerError,err,← move_add,show z + -z/2 = -(-(z/2)) by ring,neg_div,
    ← thermal_move hk X (z/2),← thermal_move hk X (-(z/2)),neg_neg,
    bracket,kmsTest,neg_div,mul_sub,sub_mul]
  simp only [mul_assoc]
  rw [show powM (gibbs 1 K) (-(z/2)) * powM (gibbs 1 K) (z/2) = 1 by
        rw [← powM_add,neg_add_cancel,powM_zero],mul_one,
      ← mul_assoc (powM _ (z/2)) (powM _ (-(z/2))),e,one_mul]

theorem weighted_hs [Nonempty ι] {K : Op ι} (hk : K.IsHermitian) (Y : Op ι)
    {z : ℂ} (hz : z.re = 1/2) :
    hs (powM (gibbs 1 K) (z/2) * Y * powM (gibbs 1 K) (z/2)) ^ 2 =
      (kms (G 1 K) Y Y).re := by
  have he : star (z/2) + z/2 = 1/2 := by
    apply Complex.ext <;> simp [hz]; ring
  rw [hs_sq,hsSq,conjTranspose_mul,conjTranspose_mul,powM_adj,
    ← mul_assoc _ _ (powM _ (z/2)),trace_mul_comm _ (powM _ (z/2))]
  simp only [mul_assoc,kms]
  rw [← mul_assoc (powM _ (z/2)),← powM_add,add_comm,he,powM_gibbs hk,
    ← mul_assoc (powM _ (star _)),← powM_add,he,powM_gibbs hk]

theorem lift_move (K X : Op ι) (z : ℂ) :
    move (liftR κ K) z (liftR κ X) = liftR κ (move K z X) := by
  rw [move,← lift_ce,← lift_ce,← lift_mul,← lift_mul,move]

theorem shift_tilt {H : Op ι} (hh : H.IsHermitian) (J : Op ι) (β y t : ℝ) :
    move (β • H) (-midZ y/2) (turn H (t+β*y/2) (tilt β H J)) = turn H t J := by
  rw [move_scaled,turn_eq hh,tilt,← move_real,← move_add,← move_add,turn_eq hh]
  congr 1
  unfold midZ
  push_cast
  ring

theorem joint_error [Nonempty ι] [Nonempty κ] {H : Op ι} (hh : H.IsHermitian)
    (J : Op ι) (ρ : Op (ι × κ)) (β y t : ℝ) :
    hs (powerError (liftR κ (β • H)) ρ (liftR κ (turn H t J)) (midZ y)) ^ 2 =
      (Fintype.card κ : ℝ)⁻¹ * ∑ i, ∑ j,
        kmsNorm (G β H) (bracket (turn H (t+β*y/2) (tilt β H J))
          (block (kmsTest (thermalJoint κ β H) ρ (midZ y)) i j)) ^ 2 := by
  have hk := lift_herm (κ := κ) (scaled_herm hh β)
  have h := weighted_err hk ρ (liftR κ (turn H (t+β*y/2) (tilt β H J))) (midZ y)
  rw [lift_move,shift_tilt hh] at h
  rw [← h,weighted_hs hk _ (midZ_re y),G_joint,kms_blocks,Complex.real_smul,
    Complex.re_ofReal_mul,thermalJoint_eq]
  have block_sub (A B : Op (ι × κ)) (i j : κ) :
      block (A-B) i j = block A i j - block B i j := rfl
  simp only [Complex.re_sum,bracket,liftR,block_sub,block_left,block_right,
    kms_sq (G_pd hh β).posSemidef]

end TwoD.D
