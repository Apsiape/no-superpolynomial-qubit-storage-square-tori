import LaneD.ShortError
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B

def dualPower (σ A : Op ι) (z : ℂ) := powM σ (1-z) * A

theorem dualPower_strip {l u : ℝ} (σ A : Op ι) :
    OnStrip l u (dualPower σ A) :=
  slab_mul (slab_pow σ (fun z => 1-z) (fun x => 1-x) (by fun_prop)
    (by fun_prop) (by intro; simp)) (slab_const A)

theorem dualPower_test {σ A : Op ι} (hp : σ.PosDef) (ht : trace σ = 1) (ha : ‖A‖ ≤ 1) :
    DualTest (dualPower σ A) := by
  refine ⟨dualPower_strip _ _,fun z hz X => ?_,fun z hz => ?_⟩
  · rw [dualPower,mul_assoc]
    exact (powM_trace hp ht (by simp [hz]) _).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha))
  · apply (hs_right _ _).trans
    rw [powM_mid_hs hp ht (show (1-z).re = 1/2 by simp [hz];ring),one_mul]
    exact ha

theorem dualPower_end {A : Op ι} (ha : ‖A‖ ≤ 1) (σ : Op ι) {z : ℂ} (hz : z.re = 1) :
    ‖dualPower σ A z‖ ≤ 1 := by
  have h := unitary_bound (powM_unitary σ (show (1-z).re = 0 by simp [hz]))
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h).trans ha)

theorem half_factor [Nonempty ι] {Y : Op ι} (hY : hs Y ≤ 1/2) :
    ∃ σ A : Op ι, σ.PosDef ∧ trace σ = 1 ∧ ‖A‖ ≤ 1 ∧ dualPower σ A (1/2) = Y := by
  let D := Y * Yᴴ
  let a := 1 - mass D
  let σ := a • gibbs 1 (0 : Op ι) + D
  have hD : D.PosSemidef := posSemidef_self_mul_conjTranspose _
  have ha : 0 < a := by
    unfold a D
    rw [mass_amp,← hs_sq]
    nlinarith [hs_nn Y]
  have hp : σ.PosDef :=
    ((gibbs_pd isHermitian_zero 1).smul ha).add_posSemidef hD
  have ht : trace σ = 1 := by
    have hd : (mass D : ℂ) = trace D := by
      exact Complex.ext rfl (Complex.nonneg_iff.mp hD.trace_nonneg).2
    rw [show σ = _ from rfl,trace_add,trace_smul,trace_gibbs isHermitian_zero,Complex.real_smul,
      mul_one,show a = 1-mass D from rfl,Complex.ofReal_sub,hd,Complex.ofReal_one,sub_add_cancel]
  let G := powM σ (1/2)
  let R := powM σ (-(1/2))
  have hR : R * G = 1 := by
    unfold R G
    rw [← powM_add,neg_add_cancel,powM_zero]
  have hG : G * R = 1 := mul_eq_one_comm.mp hR
  refine ⟨σ,R*Y,hp,ht,?_,?_⟩
  · have hle : D ≤ σ :=
      le_add_of_nonneg_left (((gibbs_pd isHermitian_zero 1).smul ha).posSemidef.nonneg)
    have h1 : σ = G * Gᴴ := by
      rw [show Gᴴ = G from (powM_half_pd σ).isHermitian.eq]
      exact (powM_sq hp).symm
    have h2 := amp_mono R hle
    rw [h1,← mul_assoc R G,hR,one_mul,← conjTranspose_mul,hR,conjTranspose_one] at h2
    rw [← Matrix.l2_opNorm_conjTranspose (R*Y)]
    apply norm_of_gram _ _ zero_le_one
    rw [conjTranspose_conjTranspose,one_pow,one_smul,conjTranspose_mul,← mul_assoc,mul_assoc R Y]
    exact h2
  · rw [dualPower,show (1:ℂ)-1/2=1/2 by norm_num,← mul_assoc,hG,one_mul]

theorem norming [Nonempty ι] (X : Op ι) :
    ∃ σ A : Op ι, σ.PosDef ∧ trace σ = 1 ∧ ‖A‖ ≤ 1 ∧
      hs X ≤ 2 * ‖trace (dualPower σ A (1/2) * X)‖ := by
  by_cases hx : hs X = 0
  · exact ⟨gibbs 1 0,0,gibbs_pd isHermitian_zero _,trace_gibbs isHermitian_zero _,
      by simp,by rw [hx]; positivity⟩
  have hp := lt_of_le_of_ne (hs_nn X) (Ne.symm hx)
  let r := (2*hs X)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have h : hs (r • Xᴴ) ≤ 1/2 := by
    rw [hs_real_smul,hs_adj,abs_of_pos hr]
    unfold r
    exact le_of_eq (by field_simp)
  obtain ⟨σ,A,hp',ht,ha,hA⟩ := half_factor h
  refine ⟨σ,A,hp',ht,ha,?_⟩
  rw [hA,smul_mul_assoc,trace_smul,norm_smul,Real.norm_of_nonneg hr.le]
  have he : (hs X)^2 ≤ ‖trace (Xᴴ*X)‖ := by rw [hs_sq,hsSq]; exact Complex.re_le_norm _
  exact (show hs X = 2 * (r*(hs X)^2) by unfold r;field_simp).le.trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hr.le) (by norm_num))

end TwoD.D
