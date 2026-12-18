import LaneB.Polar
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

abbrev ColumnMat (ι κ : Type) := Matrix ((ι × κ) × κ) ι ℂ

def stack : Op (ι × κ) →L[ℂ] ColumnMat ι κ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => Matrix.of fun i j => X i.1 (j,i.2)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

def column (X : Op (ι × κ)) := ‖stack X‖

theorem stack_apply (X : Op (ι × κ)) (i : ι × κ) (a : κ) (j : ι) :
    stack X (i,a) j = X i (j,a) := rfl

theorem stack_gram (X Y : Op (ι × κ)) :
    (stack X)ᴴ * stack Y = trOut (Xᴴ * Y) := by
  ext i j
  simp only [trOut,of_apply,Matrix.mul_apply,conjTranspose_apply]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  rfl

theorem column_sq (X : Op (ι × κ)) : column X ^ 2 = ‖trOut (Xᴴ * X)‖ := by
  rw [← stack_gram,Matrix.l2_opNorm_conjTranspose_mul_self,column,pow_two]

theorem column_one (X : Op (ι × κ)) (h : trOut (Xᴴ * X) = 1) : column X ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [column_sq,h,one_pow]
  exact unitary_bound (Submonoid.one_mem _)

theorem stack_right (X : Op (ι × κ)) (B : Op ι) :
    stack (X * (B ⊗ₖ (1 : Op κ))) = stack X * B := by
  ext ⟨i,a⟩ j
  simp [Matrix.mul_apply,stack_apply,Fintype.sum_prod_type,Matrix.one_apply]

theorem column_right (X : Op (ι × κ)) (B : Op ι) :
    column (X * (B ⊗ₖ (1 : Op κ))) ≤ column X * ‖B‖ := by
  rw [column,stack_right]
  exact Matrix.l2_opNorm_mul _ _

def colFamily (X : Op (ι × κ)) (a : κ) := Matrix.of fun i j => X i (j,a)

theorem column_pull (X A : Op (ι × κ)) :
    trOut (Xᴴ * A * X) = pull (colFamily X) A := by
  ext i j
  simp only [trOut,of_apply,pull,Matrix.sum_apply,Matrix.mul_apply,colFamily,conjTranspose_apply]

theorem column_left (A X : Op (ι × κ)) : column (A * X) ≤ ‖A‖ * column X := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg A) (show 0 ≤ column X from norm_nonneg _))
  rw [column_sq,mul_pow,column_sq,conjTranspose_mul,mul_assoc,← mul_assoc Aᴴ,
    ← mul_assoc,column_pull]
  have he := pull_mono (colFamily X) (gram_bound A ‖A‖ le_rfl)
  rw [pull_smul,← column_pull X 1,mul_one] at he
  apply (CStarAlgebra.norm_le_norm_of_le_of_nonneg he
    (pull_pos _ (Matrix.posSemidef_conjTranspose_mul_self A).nonneg)).trans_eq
  rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]

theorem column_add (X Y : Op (ι × κ)) : column (X+Y) ≤ column X + column Y := by
  rw [column,map_add]
  exact norm_add_le _ _

theorem gram_delta (X Y : Op (ι × κ)) :
    ‖trOut (Xᴴ*X) - trOut (Yᴴ*Y)‖ ≤ (column X + column Y) * column (X-Y) := by
  rw [← stack_gram,← stack_gram]
  have he : (stack X)ᴴ * stack X - (stack Y)ᴴ * stack Y =
      (stack X)ᴴ * stack (X-Y) + (stack (X-Y))ᴴ * stack Y := by
    rw [map_sub,conjTranspose_sub,Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [he,add_mul,mul_comm (column Y)]
  apply (norm_add_le _ _).trans
  simp only [column]
  apply add_le_add
  · simpa only [Matrix.l2_opNorm_conjTranspose] using
      Matrix.l2_opNorm_mul (stack X)ᴴ (stack (X-Y))
  · simpa only [Matrix.l2_opNorm_conjTranspose] using
      Matrix.l2_opNorm_mul (stack (X-Y))ᴴ (stack Y)

end TwoD.B
