import Foundation.Example
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

/-- Vectorization is continuous and complex linear. No competing matrix norms. -/
def vecHS : Op ι →L[ℂ] EuclideanSpace ℂ (ι × ι) := LinearMap.toContinuousLinearMap
  { toFun := fun A => WithLp.toLp 2 (fun p => A p.1 p.2)
    map_add' := by intro A B; rfl
    map_smul' := by intro c A; rfl }

theorem hs_entries (A : Op ι) : hsSq A = ∑ j, ∑ i, ‖A i j‖^2 := by
  simp only [hsSq, trace, diag_apply, Matrix.mul_apply, conjTranspose_apply,
    Complex.re_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem vecHS_norm (A : Op ι) : ‖vecHS A‖ = hs A := by
  rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type, hs, hs_entries, Finset.sum_comm]
  rfl

theorem hs_sq (A : Op ι) : (hs A)^2 = hsSq A := Real.sq_sqrt (hsSq_nonneg _)
theorem hs_nn (A : Op ι) : 0 ≤ hs A := Real.sqrt_nonneg _
theorem hs_adj (A : Op ι) : hs Aᴴ = hs A := by
  unfold hs hsSq
  rw [conjTranspose_conjTranspose, trace_mul_comm]

theorem hs_add (A B : Op ι) : hs (A+B) ≤ hs A + hs B := by
  simp only [← vecHS_norm, map_add]
  exact norm_add_le _ _

theorem hs_sum {τ : Type} (s : Finset τ) (f : τ → Op ι) :
    hs (∑ i ∈ s, f i) ≤ ∑ i ∈ s, hs (f i) := by
  simp only [← vecHS_norm, map_sum]
  exact norm_sum_le _ _

theorem hs_smul (c : ℂ) (A : Op ι) : hs (c • A) = ‖c‖ * hs A := by
  rw [← vecHS_norm, map_smul, norm_smul, vecHS_norm]

theorem hs_real_smul (c : ℝ) (A : Op ι) : hs (c • A) = |c| * hs A := by
  rw [← Complex.coe_smul, hs_smul, Complex.norm_real, Real.norm_eq_abs]

def colHS (A : Op ι) (j : ι) : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => A i j)

theorem hs_columns (A : Op ι) : (hs A)^2 = ∑ j, ‖colHS A j‖^2 := by
  simp only [hs_sq, hs_entries, EuclideanSpace.norm_sq_eq]
  rfl

theorem col_le (A : Op ι) (j : ι) : ‖colHS A j‖ ≤ ‖A‖ := by
  let e : EuclideanSpace ℂ ι := WithLp.toLp 2 (Pi.single j 1)
  have hn : ‖e‖ = 1 := by
    simp [e]
  have he := A.l2_opNorm_mulVec e
  rw [hn, mul_one] at he
  change ‖(EuclideanSpace.equiv ι ℂ).symm (A *ᵥ Pi.single j 1)‖ ≤ _ at he
  rw [mulVec_single_one] at he
  exact he

theorem entry_le (A : Op ι) (i j : ι) : ‖A i j‖ ≤ ‖A‖ :=
  (PiLp.norm_apply_le (colHS A j) i).trans (col_le A j)

theorem hs_left (A B : Op ι) : hs (A * B) ≤ ‖A‖ * hs B := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (hs_nn _))
  rw [hs_columns, mul_pow, hs_columns, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec (colHS B j)) 2

theorem hs_right (A B : Op ι) : hs (A * B) ≤ hs A * ‖B‖ := by
  rw [← hs_adj, conjTranspose_mul, mul_comm (hs A)]
  simpa only [Matrix.l2_opNorm_conjTranspose, hs_adj] using hs_left Bᴴ Aᴴ

theorem hs_unitary_left (U : Matrix.unitaryGroup ι ℂ) (A : Op ι) :
    hs ((U : Op ι) * A) = hs A := by
  unfold hs hsSq
  rw [conjTranspose_mul, mul_assoc, ← mul_assoc (U : Op ι)ᴴ]
  have h : (U : Op ι)ᴴ * (U : Op ι) = 1 := U.property.1
  rw [h, one_mul]

theorem hs_unitary_right (U : Matrix.unitaryGroup ι ℂ) (A : Op ι) :
    hs (A * (U : Op ι)) = hs A := by
  rw [← hs_adj, conjTranspose_mul]
  exact (hs_unitary_left (star U) Aᴴ).trans (hs_adj A)

theorem boltz_herm {H : Op ι} (h : H.IsHermitian) (t : ℝ) :
    (boltz t H).IsHermitian := (h.smul (show IsSelfAdjoint (-t) by simp [IsSelfAdjoint])).exp

theorem boltz_add (t s : ℝ) (H : Op ι) : boltz (t+s) H = boltz t H * boltz s H := by
  unfold boltz
  rw [neg_add, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl H).smul_left _).smul_right _)

theorem boltz_sq (t : ℝ) (H : Op ι) : boltz (t/2) H * boltz (t/2) H = boltz t H := by
  rw [← boltz_add, add_halves]

theorem boltz_pd {H : Op ι} (h : H.IsHermitian) (t : ℝ) : (boltz t H).PosDef := by
  have hp := posSemidef_conjTranspose_mul_self (boltz (t/2) H)
  rw [(boltz_herm h _).eq, boltz_sq] at hp
  exact hp.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)

theorem partition_pos [Nonempty ι] {H : Op ι} (h : H.IsHermitian) (t : ℝ) :
    0 < partition t H := (Complex.pos_iff.mp (boltz_pd h t).trace_pos).1

theorem G_sq [Nonempty ι] {H : Op ι} (h : H.IsHermitian) (t : ℝ) : G t H * G t H = gibbs t H := by
  unfold G gibbs
  rw [smul_mul_assoc, mul_smul_comm, boltz_sq, smul_smul, ← mul_inv]
  rw [Real.mul_self_sqrt (partition_pos h t).le]

theorem G_pd [Nonempty ι] {H : Op ι} (h : H.IsHermitian) (t : ℝ) : (G t H).PosDef :=
  (boltz_pd h _).smul (inv_pos.mpr (Real.sqrt_pos.mpr (partition_pos h _)))

theorem trace_gibbs [Nonempty ι] {H : Op ι} (h : H.IsHermitian) (t : ℝ) :
    trace (gibbs t H) = 1 := by
  have he : trace (boltz t H) = (partition t H : ℂ) := by
    apply Complex.ext
    · rfl
    · exact (Complex.pos_iff.mp (boltz_pd h t).trace_pos).2.symm
  rw [gibbs, trace_smul, Complex.real_smul, he, Complex.ofReal_inv]
  exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (partition_pos h _).ne')

theorem hs_G [Nonempty ι] {H : Op ι} (h : H.IsHermitian) (t : ℝ) :
    hs (G t H) = 1 := by
  rw [hs, hsSq, (G_pd h t).isHermitian.eq, G_sq h, trace_gibbs h]
  simp

theorem config_ne (d : Sites S) : Nonempty (Config d) := ⟨fun x => ⟨0,d.pos x⟩⟩

end TwoD

