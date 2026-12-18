import LaneB.RelativeError
import LaneB.ColumnOrbit
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem herm_order {X : Op ι} (hx : X.IsHermitian) {ε : ℝ} (h : ‖X‖ ≤ ε) :
    X ≤ ε • (1 : Op ι) := by
  have he := IsSelfAdjoint.le_algebraMap_norm_self X hx
  rw [Algebra.algebraMap_eq_smul_one] at he
  exact he.trans (smul_le_smul_of_nonneg_right h zero_le_one)

theorem close_one {X : Op ι} (hx : X.IsHermitian) {ε : ℝ} (h : ‖X-1‖ ≤ ε) : Close ε X 1 := by
  rw [Close,psd_iff,psd_iff,sub_smul,add_smul,one_smul]
  constructor
  · apply sub_le_comm.mp
    exact herm_order (Matrix.isHermitian_one.sub hx) (by rwa [norm_sub_rev])
  · rw [add_comm]
    exact sub_le_iff_le_add.mp (herm_order (hx.sub Matrix.isHermitian_one) h)

theorem close_gram {X Y : Op (ι × κ)} {δ : ℝ} (h : trOut (Yᴴ*Y) = 1)
    (hc : column (X-Y) ≤ δ) : Close ((2+δ)*δ) (trOut (Xᴴ*X)) 1 := by
  have hy := column_one Y h
  have hx : column X ≤ δ+1 := by
    have he := column_add (X-Y) Y
    rw [sub_add_cancel] at he
    exact he.trans (add_le_add hc hy)
  apply close_one
  · rw [← stack_gram]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian
  · have he := gram_delta X Y
    rw [h] at he
    apply he.trans
    exact mul_le_mul (by linarith) hc (norm_nonneg _) (by linarith [norm_nonneg (stack Y),show 0 ≤ column X from norm_nonneg _])

theorem relative_unit_close {X A U : Op ι} (ha : IsUnit A) (hu : U ∈ unitary (Op ι))
    {δ : ℝ} (h : ‖A⁻¹ * X - U‖ ≤ δ) (hd : δ < 1) : Close (3*δ) (X*Xᴴ) (A*Aᴴ) := by
  have hd' := (norm_nonneg _).trans h
  have hu' : IsUnit U := IsUnit.of_mul_eq_one _ hu.2
  have he : ‖rel (A*U) X - 1‖ ≤ δ := by
    have hf : rel (A*U) X - 1 = Uᴴ * (A⁻¹*X-U) := by
      rw [rel,Matrix.mul_inv_rev,unitary_inv hu,mul_sub,show Uᴴ * U = 1 from hu.1,mul_assoc]
    let V : unitary (Op ι) := ⟨_,hu⟩
    rw [hf]
    exact (CStarRing.norm_coe_unitary_mul (star V) _).le.trans h
  have hh := relative_order X (A*U) δ (ha.mul hu') he hd
  rw [conjTranspose_mul,mul_assoc A U,← mul_assoc U,show U * Uᴴ = 1 from hu.2,
    one_mul,psd_iff,psd_iff] at hh
  have hp := (Matrix.posSemidef_self_mul_conjTranspose A).nonneg
  rw [Close,psd_iff,psd_iff]
  exact ⟨(smul_le_smul_of_nonneg_right (by nlinarith) hp).trans hh.1,
    hh.2.trans (smul_le_smul_of_nonneg_right (by nlinarith) hp)⟩

end TwoD.B
