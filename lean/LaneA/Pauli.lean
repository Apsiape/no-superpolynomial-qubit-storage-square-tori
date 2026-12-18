import LaneA.Spin
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000


def normWrite (W : Op ι) (E : Channel Bit ι) : Op Bit →ₗ[ℂ] Op ι :=
  krausSum fun j => (Real.sqrt 2)⁻¹ • (W⁻¹ * E.K j)

theorem half_root (X : Op ι) : (Real.sqrt 2)⁻¹ • ((Real.sqrt 2)⁻¹ • X) = (2:ℂ)⁻¹ • X := by
  rw [smul_smul,← mul_inv,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2),
    ← Complex.coe_smul,Complex.ofReal_inv,Complex.ofReal_ofNat]

theorem normWrite_eq (W : Op ι) (E : Channel Bit ι) (hw : W.IsHermitian) (Z : Op Bit) :
    normWrite W E Z = (2:ℂ)⁻¹ • (W⁻¹ * E.act Z * W⁻¹) := by
  change (∑ j, ((Real.sqrt 2)⁻¹ • (W⁻¹ * E.K j)) * Z *
    ((Real.sqrt 2)⁻¹ • (W⁻¹ * E.K j))ᴴ) = _
  simp only [Channel.act,conjTranspose_smul,star_trivial,conjTranspose_mul,
    hw.inv.eq,Matrix.sum_mul,Matrix.mul_sum,Finset.smul_sum,
    Matrix.smul_mul, Matrix.mul_smul,half_root,Matrix.mul_assoc]

theorem normWrite_one (W : Op ι) (E : Channel Bit ι) (hw : W.PosDef)
    (he : thermal (W*W) E) : normWrite W E 1 = 1 := by
  have hu := W.isUnit_iff_isUnit_det.mp hw.isUnit
  have h : (2:ℂ)⁻¹ • E.act 1 = W * W := (map_smul (channelMap E) _ _).symm.trans he
  rw [normWrite_eq _ _ hw.isHermitian,← smul_mul_assoc,← mul_smul_comm,
    h,nonsing_inv_mul_cancel_left _ _ hu,mul_nonsing_inv _ hu]

theorem denormalize {W : Op ι} (hw : W.PosDef) (E : Channel Bit ι) (Z : Op Bit) :
    W * normWrite W E Z * W = (2:ℂ)⁻¹ • E.act Z := by
  have hu := W.isUnit_iff_isUnit_det.mp hw.isUnit
  rw [normWrite_eq _ _ hw.isHermitian,mul_smul_comm,smul_mul_assoc,
    ← mul_assoc W, mul_nonsing_inv_cancel_left _ _ hu,nonsing_inv_mul_cancel_right _ _ hu]

theorem joint_sandwich (W : Op ι) (X : Op (ι × Bit)) :
    jointG W * X * jointG W =
      (2:ℂ)⁻¹ • ((W ⊗ₖ (1 : Op Bit)) * X * (W ⊗ₖ (1 : Op Bit))) := by
  rw [jointG,kronecker_smul,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,half_root]

theorem normWrite_state {W : Op ι} (hw : W.PosDef) (E : Channel Bit ι) :
    withRef E.act bell = jointG W * ((4:ℂ) • liftRef (normWrite W E) bell) * jointG W := by
  rw [joint_sandwich,mul_smul_comm,smul_mul_assoc,smul_smul]
  ext ⟨i,a⟩ ⟨j,b⟩
  have h : block ((W ⊗ₖ (1 : Op Bit)) * liftRef (normWrite W E) bell *
      (W ⊗ₖ (1 : Op Bit))) a b = (2:ℂ)⁻¹ • E.act (block bell a b) := by
    rw [block_right,block_left]
    exact denormalize hw E (block bell a b)
  change E.act (block bell a b) i j = _ * block _ a b i j
  rw [h,Matrix.smul_apply,smul_eq_mul]
  ring

theorem cp_ratio (T : Op Bit →ₗ[ℂ] Op ι) (ht : T 1 = 1) (hc : CPMap T) :
    ((4:ℂ) • liftRef T bell).PosSemidef ∧
    ((4:ℂ) • (1 : Op (ι × Bit)) - (4:ℂ) • liftRef T bell).PosSemidef := by
  refine ⟨(hc _ bell_psd).smul (by norm_num : (0:ℂ) ≤ 4),?_⟩
  have hh : (liftRef T (1-bell)).PosSemidef := hc _ bell_le
  rw [map_sub,lift_one T ht] at hh
  rw [← smul_sub]
  exact hh.smul (by norm_num : (0:ℂ) ≤ 4)

theorem pauli_ratio (W : Op ι) (E : Channel Bit ι) (hw : W.PosDef) (he : thermal (W*W) E) :
    Ratio W E ((4:ℂ) • liftRef (normWrite W E) bell) (fun i => normWrite W E (pauli i)) := by
  have ht := normWrite_one W E hw he
  obtain ⟨h1,h2⟩ := cp_ratio _ ht (kraus_cp _)
  exact ⟨normWrite_state hw E,h1,h2,lifted_bell _ ht,bloch_map _ ht (kraus_psd _)⟩

theorem pauli_exists (W : Op ι) (E : Channel Bit ι) (hw : W.PosDef) (he : thermal (W*W) E) :
    ∃ X A, Ratio W E X A := ⟨_,_,pauli_ratio W E hw he⟩

end TwoD.A

