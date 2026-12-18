import Foundation.Strip
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open NormedSpace
abbrev Super (ι : Type) [Fintype ι] := Op ι →L[ℝ] Op ι

def leftM (A : Op ι) : Super ι := ContinuousLinearMap.mul ℝ (Op ι) A
def rightM (A : Op ι) : Super ι := (ContinuousLinearMap.mul ℝ (Op ι)).flip A
def ad (K : Op ι) : Super ι := leftM K - rightM K

theorem ad_apply (K X : Op ι) : ad K X = bracket K X := rfl

theorem exp_map_series {R E : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (p : R →L[ℝ] E) (A : R) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • p (A^n)) (p (exp A)) := by
  have h := p.hasSum (expSeries_hasSum_exp (𝕂 := ℝ) A)
  simpa only [expSeries_apply_eq, map_smul] using h

theorem exp_applied {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (X : E) :
    HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • ((A^n) X)) (exp A X) := by
  exact exp_map_series (ContinuousLinearMap.apply ℝ E X) A

theorem exp_left (K X : Op ι) : exp (leftM K) X = exp K * X := by
  apply (exp_applied (leftM K) X).unique
  have h := expSeries_hasSum_exp (𝕂 := ℝ) K
  rw [expSeries_apply_eq'] at h
  apply (h.mul_right X).congr_fun
  intro n
  have hp : (leftM K ^ n) X = K^n * X := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', mul_assoc]
      rfl
  rw [hp, smul_mul_assoc]

theorem exp_right (K X : Op ι) : exp (rightM K) X = X * exp K := by
  apply (exp_applied (rightM K) X).unique
  have h := expSeries_hasSum_exp (𝕂 := ℝ) K
  rw [expSeries_apply_eq'] at h
  apply (h.mul_left X).congr_fun
  intro n
  have hp : (rightM K ^ n) X = X * K^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ, ← mul_assoc]
      rfl
  rw [hp, mul_smul_comm]

theorem kick_exp (s : ℝ) (K X : Op ι) : kick K s X = exp (s • ad K) X := by
  have he : s • ad K = leftM (s • K) + rightM ((-s) • K) := by
    apply ContinuousLinearMap.ext
    intro Y
    change s • (K*Y - Y*K) = (s • K)*Y + Y*((-s) • K)
    rw [smul_mul_assoc, mul_smul_comm, neg_smul, smul_sub, sub_eq_add_neg]
  have hc (A B : Op ι) : Commute (leftM A) (rightM B) := by
    apply ContinuousLinearMap.ext
    intro Y
    exact (mul_assoc A Y B).symm
  let _ : NormedAlgebra ℚ (Super ι) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hh := NormedSpace.exp_add_of_commute (𝔸 := Super ι) (hc (s • K) ((-s) • K))
  rw [he]
  erw [hh, mul_apply_eq_comp, exp_left, exp_right]
  rw [kick, boltz, boltz, neg_neg, mul_assoc]

theorem exp_bound_of_iterate {R E : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (s C : ℝ) (K : R) (p : R →L[ℝ] E) (X : E)
    (h : |s| * C ≤ 1/2) (hC : 0 ≤ C)
    (had : ∀ n : ℕ, ‖p (K ^ n)‖ ≤ C^n * (n.factorial : ℝ) * ‖X‖) :
    ‖p (exp (s • K))‖ ≤ 2 * ‖X‖ := by
  have hg := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).mul_right ‖X‖
  norm_num only [show ((1:ℝ)-1/2)⁻¹ = 2 by norm_num] at hg
  apply (exp_map_series p _).norm_le_of_bounded hg
  intro n
  rw [smul_pow, map_smul, norm_smul, norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_nonneg (by positivity), Real.norm_eq_abs, abs_pow]
  calc
    _ ≤ (n.factorial : ℝ)⁻¹ * (|s|^n * (C^n * (n.factorial : ℝ) * ‖X‖)) := by
      gcongr
      exact had n
    _ = (|s| * C)^n * ‖X‖ := by
      have hn : (n.factorial : ℝ) ≠ 0 := by positivity
      rw [mul_pow]
      field_simp
    _ ≤ _ := by gcongr

theorem kick_bound_of_ad (s C : ℝ) (K X : Op ι)
    (h : |s| * C ≤ 1/2) (hC : 0 ≤ C)
    (had : ∀ n : ℕ, ‖(ad K ^ n) X‖ ≤ C^n * (n.factorial : ℝ) * ‖X‖) :
    ‖kick K s X‖ ≤ 2 * ‖X‖ := by
  rw [kick_exp]
  have hh := exp_bound_of_iterate s C (ad K) (ContinuousLinearMap.apply ℝ (Op ι) X) X h hC
  simp only [ContinuousLinearMap.apply_apply] at hh
  exact hh had

end TwoD
