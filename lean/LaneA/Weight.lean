import LaneA.Observe
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 175000


theorem move_sub (H : Op ι) (z : ℂ) (A B : Op ι) :
    move H z (A-B) = move H z A - move H z B := by simp only [move,mul_sub,sub_mul]

theorem move_one (H : Op ι) (z : ℂ) : move H z 1 = 1 := by
  rw [move,mul_one,← ce_add,add_neg_cancel,ce_zero]

def moveMap (H : Op ι) (z : ℂ) : Op ι →L[ℂ] Op ι :=
  LinearMap.toContinuousLinearMap {
    toFun := move H z
    map_add' := move_sum H z
    map_smul' := move_scale H z
  }

def liftK (K : Op ι) : Op ι →L[ℂ] EuclideanSpace ℂ (ι × ι) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => vecHS (move K (-(1/4)) X * G 1 K)
    map_add' := by intros; rw [move_sum,add_mul,map_add]
    map_smul' := by intros; rw [move_scale,smul_mul_assoc,map_smul];rfl
  }

theorem move_trace (H A : Op ι) (z : ℂ) : trace (move H z A) = trace A := by
  rw [move,trace_mul_comm _ (ce H (-z)),← mul_assoc,← ce_add,neg_add_cancel,ce_zero,one_mul]

theorem G_move_half (K A : Op ι) :
    G 1 K * move K (1/2) A = A * G 1 K := by
  rw [G,smul_mul_assoc,mul_smul_comm,move,← mul_assoc,← mul_assoc]
  have he : boltz (1/2) K = ce K (-(1/2)) := by simpa using (ce_real K (-(1/2))).symm
  rw [he,← ce_add,neg_add_cancel,ce_zero,one_mul]

theorem liftK_pair {K : Op ι} (hk : K.IsHermitian) (X Y : Op ι) :
    trace ((move K (-(1/4)) X * G 1 K)ᴴ * (move K (-(1/4)) Y * G 1 K)) =
      kms (G 1 K) X Y := by
  have hw : (G 1 K).IsHermitian := (boltz_herm hk _).smul (by simp [IsSelfAdjoint])
  rw [conjTranspose_mul,hw.eq,move_star hk,← move_trace K _ (1/4)]
  simp only [move_mul,move_G,← move_add,show (1/4:ℂ) + -star (-(1/4:ℂ)) = 1/2 by
    simp; ring,add_neg_cancel,move_zero,G_move_half]
  rw [kms,← mul_assoc (Xᴴ * G 1 K) Y (G 1 K),trace_mul_comm _ (G 1 K)]
  simp only [mul_assoc]

theorem liftK_norm {K : Op ι} (hk : K.IsHermitian) (X : Op ι) :
    ‖liftK K X‖ = kmsNorm (G 1 K) X := by
  change ‖vecHS _‖ = _
  rw [vecHS_norm,hs,hsSq,liftK_pair hk,kmsNorm]

theorem liftK_le [Nonempty ι] {K : Op ι} (hk : K.IsHermitian) (X : Op ι) :
    ‖liftK K X‖ ≤ ‖X‖ := by
  let W := G 1 K
  rw [liftK_norm hk]
  apply Real.sqrt_le_iff.mpr
  refine ⟨norm_nonneg _,?_⟩
  have he := trace_cs (X * W) (W * X)
  have hw := (G_pd hk 1).isHermitian
  rw [conjTranspose_mul,show Wᴴ = W from hw.eq,← mul_assoc] at he
  apply ((Complex.re_le_norm _).trans he).trans
  apply (mul_le_mul (hs_left X W) (hs_right W X) (hs_nn _) (mul_nonneg (norm_nonneg _) (hs_nn _))).trans
  rw [show hs W = 1 from hs_G hk 1,one_mul,mul_one,pow_two]

theorem move_op [Nonempty ι] {K : Op ι} (hk : K.IsHermitian) (X : Op ι) (y : ℝ) :
    ‖move K (y*Complex.I) X‖ = ‖X‖ := by
  have le (t : ℝ) (A : Op ι) : ‖move K (t*Complex.I) A‖ ≤ ‖A‖ := by
    rw [move,← neg_mul,← Complex.ofReal_neg]
    apply (norm_mul_le _ _).trans
    rw [CStarRing.norm_of_mem_unitary (ce_unitary hk (-t)),mul_one]
    apply (norm_mul_le _ _).trans
    rw [CStarRing.norm_of_mem_unitary (ce_unitary hk t),one_mul]
  refine le_antisymm (le y _) ?_
  simpa only [← move_add,Complex.ofReal_neg,neg_mul,neg_add_cancel,move_zero] using
    le (-y) (move K (y*Complex.I) X)

theorem move_hs {K : Op ι} (hk : K.IsHermitian) (X : Op ι) (y : ℝ) :
    hs (move K (y*Complex.I) X) = hs X := by
  let U : Matrix.unitaryGroup ι ℂ := ⟨_,ce_unitary hk y⟩
  let V : Matrix.unitaryGroup ι ℂ := ⟨_,ce_unitary hk (-y)⟩
  rw [move,← neg_mul,← Complex.ofReal_neg,hs_unitary_right V,hs_unitary_left U]

theorem liftK_turn {K H : Op ι} (hh : H.IsHermitian) (β : ℝ) (he : K = β • H)
    (t : ℝ) (X : Op ι) :
    ‖liftK K (turn H t X)‖ = ‖liftK K X‖ := by
  subst K
  have hk : (β • H).IsHermitian := hh.smul (by simp [IsSelfAdjoint])
  rw [liftK_norm hk,liftK_norm hk,G_scale,kmsNorm,kmsNorm,kms,kms,turn_star hh]
  rw [turn_eq hh,turn_eq hh]
  conv_lhs =>
    rw [← move_G H β (Complex.I*t)]
  simp only [← move_mul,move_trace]


theorem move_diff (K X : Op ι) : Differentiable ℂ (fun z => move K z X) :=
  ((ce_diff K).mul_const X).mul ((ce_diff K).comp differentiable_id.neg)

theorem move_norm [Nonempty ι] {K : Op ι} (hk : K.IsHermitian) (z : ℂ) (X : Op ι) :
    ‖move K z X‖ = ‖move K z.re X‖ := by
  conv_lhs => rw [← Complex.re_add_im z,add_comm,move_add,move_op hk]

theorem move_hs_re {K : Op ι} (hk : K.IsHermitian) (z : ℂ) (X : Op ι) :
    hs (move K z X * G 1 K) = hs (move K z.re X * G 1 K) := by
  conv_lhs =>
    rw [← Complex.re_add_im z,add_comm,move_add,← move_G K 1 (z.im*Complex.I),
      ← move_mul,move_hs hk]

theorem move_swap (K X : Op ι) (z w : ℂ) : move K z (move K w X) = move K w (move K z X) := by
  rw [← move_add,add_comm,move_add]

theorem move_scaled (H X : Op ι) (β : ℝ) (z : ℂ) :
    move (β • H) z X = move H (z*β) X := by
  simp only [move,ce,neg_mul,← Complex.coe_smul,smul_smul]

theorem weighted_product (K U Y V : Op ι) (z : ℂ) :
    move K z U * (move K (-(1/4)) Y * G 1 K) * move K (-z) V =
    move K (-(1/4)) (move K (z+1/4) U * Y * move K (-(z+1/4)) V) * G 1 K := by
  have he : G 1 K * move K (-z) V = move K (-z-1/2) V * G 1 K := by
    rw [← G_move_half,← move_add,show (1/2:ℂ)+(-z-1/2) = -z by ring]
  rw [move_mul,move_mul,← move_add,← move_add,show -(1/4:ℂ)+(z+1/4) = z by ring,
    show -(1/4:ℂ) + -(z+1/4) = -z-1/2 by ring]
  simp only [mul_assoc,he]

end TwoD.A
