import LaneJ.Tile

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {s t u v : Finset S} {A B X Y : Alg d}


theorem inv_left {A : Op ι} (h : IsUnit A) : A⁻¹*A = 1 :=
  Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp h)

theorem inv_right {A : Op ι} (h : IsUnit A) : A*A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp h)

theorem sup_inverse (h : Supported d s A) (ha : IsUnit A) : Supported d s A⁻¹ := by
  rw [support_iff_miss] at h ⊢
  intro x hx i j
  have he := (h x hx i j).eq
  change A⁻¹ * _ = _ * A⁻¹
  calc
    _ = A⁻¹ * (unitAt d x i j * A) * A⁻¹ := by
      rw [mul_assoc, mul_assoc, inv_right ha,mul_one]
    _ = _ := by rw [← he,← mul_assoc,inv_left ha,one_mul]

theorem sup_sqrt (h : Supported d s A) : Supported d s (CFC.sqrt A) := by
  rw [support_iff_miss] at h ⊢
  intro x hx i j
  exact (h x hx i j).cfcₙ_nnreal NNReal.sqrt

theorem h_upper {T : Alg d} (h : T.IsHermitian) {a : ℝ} (ht : ‖T‖ ≤ a) :
    T ≤ a • (1 : Alg d) := by
  have hb := IsSelfAdjoint.le_algebraMap_norm_self T h
  rw [Algebra.algebraMap_eq_smul_one] at hb
  exact hb.trans (scale_bound ht zero_le_one)

theorem h_interval {T : Alg d} (h : T.IsHermitian) (ht : ‖T‖ ≤ 1/2) :
    (1/2 : ℝ) • (1 : Alg d) ≤ 1-T ∧ 1-T ≤ (3/2 : ℝ) • (1 : Alg d) := by
  have hu := h_upper h ht
  have hd := h_upper h.neg (show ‖-T‖ ≤ 1/2 by rwa [norm_neg])
  constructor
  · calc
      _ = 1 - (1/2:ℝ) • (1 : Alg d) := by module
      _ ≤ _ := sub_le_sub_left hu _
  · calc
      _ = 1 + -T := sub_eq_add_neg ..
      _ ≤ 1 + (1/2:ℝ) • (1 : Alg d) := add_le_add le_rfl hd
      _ = _ := by module

theorem root_unit {M : Alg d} (h : (1/2:ℝ) • (1 : Alg d) ≤ M) :
    IsUnit (CFC.sqrt M) := by
  have hp : IsStrictlyPositive ((1/2:ℝ) • (1 : Alg d)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact ⟨by rw [Algebra.algebraMap_eq_smul_one]; exact ((Matrix.nonneg_iff_posSemidef.mp (show (0:Alg d) ≤ 1 from zero_le_one)).smul (by norm_num : (0:ℝ) ≤ 1/2)).nonneg,
      (isUnit_iff_ne_zero.mpr (by norm_num : (1/2:ℝ) ≠ 0)).map _⟩
  exact (IsStrictlyPositive.sqrt M (show IsStrictlyPositive M from
    ⟨hp.nonneg.trans h,CStarAlgebra.isUnit_of_le _ h hp⟩)).isUnit

theorem root_inverse_bound {M : Alg d} (h : (1/2:ℝ) • (1 : Alg d) ≤ M)
    {P : Alg d} (hp : P*Pᴴ = M) (hi : IsUnit P) : ‖P⁻¹‖ ≤ 2 := by
  have he := amp_mono P⁻¹ h
  rw [← hp,← mul_assoc,inv_left hi,one_mul,← conjTranspose_mul,inv_left hi,
    conjTranspose_one,mul_smul_comm,mul_one,smul_mul_assoc] at he
  have hn := bound_scale (by norm_num : (0:ℝ) ≤ 2) he
  rw [smul_smul,show (2:ℝ)*(1/2)=1 by norm_num,one_smul] at hn
  have hu := norm_of_gram (P⁻¹)ᴴ 2 (by norm_num) (by
    rw [conjTranspose_conjTranspose]
    exact hn.trans (scale_bound (by norm_num) zero_le_one))
  rwa [Matrix.l2_opNorm_conjTranspose] at hu

theorem subtract_root (h : Supported d s A) (ha : A.IsHermitian) (hc : ‖A‖ ≤ 1/2) :
    ∃ P : Alg d, Supported d s P ∧ IsUnit P ∧ ‖P‖ ≤ 2 ∧ ‖P⁻¹‖ ≤ 2 ∧ P*Pᴴ = 1-A := by
  have hi := h_interval ha hc
  have hp : 0 ≤ 1-A := ((Matrix.nonneg_iff_posSemidef.mp (show (0:Alg d) ≤ 1 from zero_le_one) |>.smul (by norm_num : (0:ℝ) ≤ 1/2)).nonneg).trans hi.1
  have hs := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (1-A))).isHermitian
  have hh : CFC.sqrt (1-A) * (CFC.sqrt (1-A))ᴴ = 1-A := by
    rw [hs.eq,CFC.sqrt_mul_sqrt_self _ hp]
  have hu := root_unit hi.1
  refine ⟨_,sup_sqrt (sup_sub (sup_one d s) h),hu,?_,root_inverse_bound hi.1 hh hu,hh⟩
  apply norm_of_gram _ _ (by norm_num)
  rw [hs.eq,CFC.sqrt_mul_sqrt_self _ hp]
  exact hi.2.trans (scale_bound (by norm_num) zero_le_one)

end TwoD.J
