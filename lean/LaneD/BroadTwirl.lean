import LaneD.BroadAverage
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

theorem twirl_change (x : S) (X : Op (Config d × κ)) :
    X - amplify (twirl x) X = (d.dim x : ℝ)⁻¹ •
      ∑ a, ∑ b, liftR κ (unitAt d x a b) * bracket (liftR κ (unitAt d x b a)) X := by
  have he (Y : Alg d) : Y - twirl x Y =
      (d.dim x : ℝ)⁻¹ • ∑ a, ∑ b, unitAt d x a b * bracket (unitAt d x b a) Y := by
    simp only [bracket,mul_sub,← mul_assoc,Finset.sum_sub_distrib,smul_sub]
    congr 1
    simpa only [twirl,mul_one,one_mul,smul_mul_assoc,Matrix.sum_mul] using
      (congrArg (fun Z : Alg d => Z * Y) (twirl_one d x)).symm
  apply block_ext
  intro i j
  have hsub (A B : Op (Config d × κ)) : block (A-B) i j = block A i j - block B i j := rfl
  have hsm (c : ℝ) (A : Op (Config d × κ)) : block (c • A) i j = c • block A i j := rfl
  rw [hsub,block_amplify,he,hsm]
  simp only [block_sum_aux,bracket,liftR,block_left,block_right,hsub]

theorem twirl_lip (x : S) (X : Op (Config d × κ)) {δ : ℝ}
    (he : ∀ a b, ‖bracket (liftR κ (unitAt d x a b)) X‖ ≤ δ) :
    ‖X - amplify (twirl x) X‖ ≤ (d.dim x:ℝ)^2 * δ := by
  rw [twirl_change,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have ht : (1:ℝ) ≤ d.dim x := by exact_mod_cast d.pos x
  apply (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ ht)).trans
  refine (norm_sum_le _ _).trans ?_
  have hg (a b) : ‖liftR κ (unitAt d x a b) * bracket (liftR κ (unitAt d x b a)) X‖ ≤ δ :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      ((lift_norm _).trans (unit_norm _ _ _))).trans (he _ _))
  apply (Finset.sum_le_sum (fun a _ => (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun b _ => hg a b))).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Local,Fintype.card_fin,nsmul_eq_mul,pow_two,mul_assoc]

end TwoD.D
