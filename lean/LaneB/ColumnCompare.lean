import LaneB.Recovery
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem lift_sub (A B : Op ι) : liftR κ (A-B) = liftR κ A - liftR κ B := by
  ext i j
  simp [liftR,sub_mul]

theorem lift_mono {A B : Op ι} (h : A ≤ B) : liftR κ A ≤ liftR κ B := by
  rw [Matrix.le_iff,← lift_sub]
  exact (Matrix.le_iff.mp h).kronecker (Matrix.PosSemidef.one)

theorem lift_norm (A : Op ι) : ‖liftR κ A‖ ≤ ‖A‖ := by
  apply norm_of_gram _ _ (norm_nonneg _)
  rw [← lift_adj,← lift_mul]
  apply (lift_mono (gram_bound A ‖A‖ le_rfl)).trans_eq
  rw [liftR,smul_kronecker,one_kronecker_one]

def liftC (κ : Type) [DecidableEq κ] [Fintype κ] : Op ι →L[ℂ] Op (ι × κ) :=
  LinearMap.toContinuousLinearMap {
    toFun := liftR κ
    map_add' := by intros; rw [liftR,liftR,liftR,add_kronecker]
    map_smul' := by intros; rw [liftR,liftR,smul_kronecker]; rfl }

theorem lift_diff {g : ℂ → Op ι} (h : Differentiable ℂ g) :
    Differentiable ℂ (fun z => liftR κ (g z)) :=
  by
    have h1 := (liftC (ι := ι) κ).differentiable.comp h
    exact h1

theorem unitary_star {U : Op ι} (hu : U ∈ unitary (Op ι)) : Uᴴ ∈ unitary (Op ι) := by
  let V : unitary (Op ι) := ⟨_,hu⟩
  exact (star V).property

theorem column_compare {U V : Op (ι × κ)} {S T : Op ι}
    (hv : V ∈ unitary (Op (ι × κ))) (hs : S ∈ unitary (Op ι))
    {X : Op (ι × κ)} (hx : column X ≤ 1) :
    column (U * X * liftR κ Sᴴ - V * X * liftR κ Tᴴ) ≤ ‖U-V‖ + ‖S-T‖ := by
  have he : U * X * liftR κ Sᴴ - V * X * liftR κ Tᴴ =
      (U-V)*X*liftR κ Sᴴ + V*X*liftR κ (S-T)ᴴ := by
    rw [conjTranspose_sub,lift_sub,sub_mul,sub_mul,mul_sub]
    abel
  rw [he]
  apply (column_add _ _).trans
  apply add_le_add
  · apply (column_right _ _).trans
    apply (mul_le_of_le_one_right (norm_nonneg _) (unitary_bound (unitary_star hs))).trans
    exact (column_left _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
  · apply (column_right _ _).trans
    rw [Matrix.l2_opNorm_conjTranspose]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact (column_left _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (unitary_bound hv)).trans hx)

theorem link_compare {U V : Op (ι × κ)} {S T : Op ι}
    (hv : V ∈ unitary (Op (ι × κ))) (hs : S ∈ unitary (Op ι)) :
    ‖Uᴴ * liftR κ S - Vᴴ * liftR κ T‖ ≤ ‖U-V‖ + ‖S-T‖ := by
  have he : Uᴴ * liftR κ S - Vᴴ * liftR κ T =
      (U-V)ᴴ * liftR κ S + Vᴴ * liftR κ (S-T) := by
    rw [conjTranspose_sub,lift_sub,sub_mul,mul_sub]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · apply (norm_mul_le _ _).trans
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_le_of_le_one_right (norm_nonneg _) (unitary_bound (lift_unitary hs))
  · apply (norm_mul_le _ _).trans
    exact (mul_le_of_le_one_left (norm_nonneg _) (unitary_bound (unitary_star hv))).trans
      (lift_norm _)

end TwoD.B
