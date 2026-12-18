import LaneB.BandRecovery
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem gram_comm (U C : Op ι) :
    bracket U (Cᴴ*C) = Cᴴ * bracket U C - (bracket Uᴴ C)ᴴ * C := by
  simp only [bracket,conjTranspose_sub,conjTranspose_mul,conjTranspose_conjTranspose]
  noncomm_ring

theorem weighted_entry (U C : Op ι) :
    ‖bracket U (Cᴴ*C)‖ ≤ ‖C‖ * (‖bracket Uᴴ C‖ + ‖bracket U C‖) := by
  rw [gram_comm,mul_add,add_comm (‖C‖ * ‖bracket Uᴴ C‖),mul_comm ‖C‖ ‖bracket Uᴴ C‖]
  apply (norm_sub_le _ _).trans
  simpa only [Matrix.l2_opNorm_conjTranspose] using
    add_le_add (norm_mul_le Cᴴ (bracket U C)) (norm_mul_le (bracket Uᴴ C)ᴴ C)

theorem gram_stack_comm (U : Op ι) (C : Op (ι × κ)) :
    bracket U (trOut (Cᴴ*C)) =
    (stack C)ᴴ * stack (bracket (liftR κ U) C) -
      (stack (bracket (liftR κ Uᴴ) C))ᴴ * stack C := by
  rw [stack_gram,stack_gram,lift_adj,bracket,← trOut_left,← trOut_right]
  have he (A B : Op (ι × κ)) : trOut A - trOut B = trOut (A-B) := by
    ext i j
    simp [trOut,Finset.sum_sub_distrib]
  rw [he,he,← gram_comm]
  rfl

theorem gram_column_bound (U : Op ι) (C : Op (ι × κ)) :
    ‖bracket U (trOut (Cᴴ*C))‖ ≤ column C *
      (column (bracket (liftR κ U) C) + column (bracket (liftR κ Uᴴ) C)) := by
  rw [gram_stack_comm,mul_add,mul_comm (column C) (column (bracket (liftR κ Uᴴ) C))]
  apply (norm_sub_le _ _).trans
  simpa only [column,Matrix.l2_opNorm_conjTranspose] using add_le_add
    (Matrix.l2_opNorm_mul (stack C)ᴴ (stack (bracket (liftR κ U) C)))
    (Matrix.l2_opNorm_mul (stack (bracket (liftR κ Uᴴ) C))ᴴ (stack C))

theorem column_comm {C : Op (ι × κ)} (hc : column C ≤ 1) {U Y : Op ι}
    (hy : Commute (liftR κ Y) C) :
    column (bracket (liftR κ U) C) ≤ 2 * ‖U-Y‖ := by
  have he : bracket (liftR κ U) C = liftR κ (U-Y)*C - C*liftR κ (U-Y) := by
    rw [bracket,lift_sub,sub_mul,mul_sub,hy.eq]
    abel
  rw [he,two_mul]
  apply (show column (liftR κ (U-Y)*C - C*liftR κ (U-Y)) ≤
      column (liftR κ (U-Y)*C) + column (C*liftR κ (U-Y)) from by
        simp only [column,map_sub]; exact norm_sub_le _ _).trans
  exact add_le_add ((column_left _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hc).trans (lift_norm _)))
    ((column_right _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hc))

theorem transport_comm {Q : Op ι} (hq : Q ∈ unitary (Op ι)) (U : Op ι)
    (X : Op (ι × κ)) : bracket (liftR κ U) (revolve Q X) =
    revolve Q (bracket (liftR κ (Qᴴ*U*Q)) X) := by
  have h : liftR κ Q * liftR κ Qᴴ = 1 := by rw [← lift_mul,show Q * Qᴴ = 1 from hq.2,lift_one]
  simp only [bracket,revolve,lift_mul,mul_sub,sub_mul,← mul_assoc,h,one_mul]
  simp only [mul_assoc,h,mul_one]


end TwoD.B
