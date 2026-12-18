import LaneB.Columns
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def liftR (κ : Type) [DecidableEq κ] (A : Op ι) : Op (ι × κ) := A ⊗ₖ (1:Op κ)

theorem lift_mul (A B : Op ι) : liftR κ (A*B) = liftR κ A * liftR κ B := by
  rw [liftR,liftR,liftR,← mul_kronecker_mul,one_mul]

theorem lift_one : liftR κ (1:Op ι) = 1 := by rw [liftR,one_kronecker_one]

theorem lift_adj (A : Op ι) : liftR κ Aᴴ = (liftR κ A)ᴴ := by
  rw [liftR,liftR,conjTranspose_kronecker,conjTranspose_one]

theorem lift_inv (A : Op ι) : liftR κ A⁻¹ = (liftR κ A)⁻¹ := by
  rw [liftR,liftR,Matrix.inv_kronecker]
  simp

theorem inv_l {A : Op ι} (ha : IsUnit A) : A⁻¹*A = 1 :=
  Matrix.nonsing_inv_mul _ (A.isUnit_iff_isUnit_det.mp ha)

theorem inv_r {A : Op ι} (ha : IsUnit A) : A*A⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (A.isUnit_iff_isUnit_det.mp ha)

theorem unitary_inv {U : Op ι} (hu : U ∈ unitary (Op ι)) : U⁻¹ = Uᴴ :=
  Matrix.inv_eq_left_inv hu.1

theorem lift_unit {X : Op ι} (hx : IsUnit X) : IsUnit (liftR κ X) :=
  IsUnit.of_mul_eq_one _ (show liftR κ X * liftR κ X⁻¹ = 1 by rw [← lift_mul,inv_r hx,lift_one])

theorem lift_unitary {U : Op ι} (hu : U ∈ unitary (Op ι)) : liftR κ U ∈ unitary (Op (ι × κ)) := by
  have h : (liftR κ U)ᴴ * liftR κ U = 1 := by
    rw [← lift_adj,← lift_mul,show Uᴴ * U = 1 from hu.1,lift_one]
  exact ⟨h,mul_eq_one_comm.mp h⟩

theorem normalize_columns (X : Op (ι × κ)) (R : Op ι) (hr : IsUnit R)
    (he : trOut (Xᴴ*X) = Rᴴ*R) :
    trOut ((X * liftR κ R⁻¹)ᴴ * (X * liftR κ R⁻¹)) = 1 := by
  rw [conjTranspose_mul,← lift_adj,mul_assoc,← mul_assoc Xᴴ,liftR,liftR,trOut_left,trOut_right,he,
    mul_assoc Rᴴ,inv_r hr,mul_one,← conjTranspose_mul,inv_r hr,conjTranspose_one]

theorem recovery (X : Op (ι × κ)) (D : Op ι) (hd : D.PosDef) (he : trOut (Xᴴ*X) = D) :
    let B := X * ((CFC.sqrt D)⁻¹ ⊗ₖ (1 : Op κ))
    trOut (Bᴴ * B) = 1 := by
  have hn := hd.posSemidef.nonneg
  have hh : (CFC.sqrt D)ᴴ = CFC.sqrt D := (CFC.sqrt_nonneg D).isSelfAdjoint
  apply normalize_columns X (CFC.sqrt D) ((CFC.isUnit_sqrt_iff D hn).mpr hd.isUnit)
  rw [he,hh,CFC.sqrt_mul_sqrt_self D hn]

end TwoD.B
