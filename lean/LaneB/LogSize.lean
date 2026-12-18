import LaneB.CleanBand
import LaneB.IsolatedPolar
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

open NormedSpace
open scoped Pointwise

theorem herm_exp_bound {A : Op ι} (ha : A.IsHermitian) : ‖exp A‖ ≤ Real.exp ‖A‖ := by
  rw [← CFC.real_exp_eq_normedSpace_exp (show IsSelfAdjoint A from ha)]
  refine norm_cfc_le (Real.exp_pos _).le fun t ht => ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  exact (Real.le_norm_self _).trans (IsometricContinuousFunctionalCalculus.norm_spectrum_le A ht ha)

theorem log_side {A : Op ι} (ha : A.IsHermitian) {b : ℝ}
    (he : ‖exp A‖ ≤ Real.exp b) {t : ℝ} (ht : t ∈ spectrum ℝ A) : t ≤ b := by
  have h := norm_apply_le_norm_cfc Real.exp A ht Real.continuous_exp.continuousOn ha
  rw [CFC.real_exp_eq_normedSpace_exp (show IsSelfAdjoint A from ha),
    Real.norm_of_nonneg (Real.exp_pos _).le] at h
  exact Real.exp_le_exp.mp (h.trans he)

theorem log_two_sides {A : Op ι} (ha : A.IsHermitian) {b : ℝ} (hb : 0 ≤ b)
    (he : ‖exp A‖ ≤ Real.exp b) (hf : ‖exp (-A)‖ ≤ Real.exp b) : ‖A‖ ≤ b := by
  have hid : cfc (id : ℝ → ℝ) A = A := cfc_id ℝ A ha
  rw [← hid]
  apply norm_cfc_le hb
  intro t ht
  have hu : -t ∈ spectrum ℝ (-A) := by rw [← spectrum.neg_eq,Set.mem_neg,neg_neg]; exact ht
  rw [id,Real.norm_eq_abs]
  exact abs_le.mpr ⟨neg_le.mp (log_side ha.neg hf hu),log_side ha he ht⟩

theorem half_norm {K : Op ι} (hk : K.IsHermitian) :
    ‖boltz (1/2) K‖ ≤ Real.exp (‖K‖/2) ∧ ‖(boltz (1/2) K)⁻¹‖ ≤ Real.exp (‖K‖/2) := by
  have he : (boltz (1/2) K)⁻¹ = boltz (-(1/2)) K := by
    apply Matrix.inv_eq_left_inv
    rw [← boltz_add,neg_add_cancel]; simp [boltz,exp_zero]
  have h (t : ℝ) : ‖boltz t K‖ ≤ Real.exp (|-t| * ‖K‖) := by
    have hu := herm_exp_bound (hk.smul (show IsSelfAdjoint (-t) by simp [IsSelfAdjoint]))
    rwa [norm_smul,Real.norm_eq_abs] at hu
  rw [he]
  constructor <;> apply (h _).trans_eq <;> congr 1 <;> norm_num <;> ring

theorem sandwich_size {G D : Op ι} {x y : ℝ}
    (hg : ‖G‖ ≤ Real.exp (x/2)) (hd : ‖D‖ ≤ Real.exp y) :
    ‖G*D*G‖ ≤ Real.exp (x+y) := by
  have he : Real.exp (x/2)*Real.exp y*Real.exp (x/2) = Real.exp (x+y) := by
    rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
  apply le_trans _ he.le
  exact (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul hg hd (norm_nonneg _) (Real.exp_pos _).le)) hg (norm_nonneg _) (by positivity))

theorem dressed_size {K Y : Op ι} (hk : K.IsHermitian) (hy : IsUnit Y)
    {b : ℝ} (hb : 0 ≤ b) (h1 : ‖zGram Y‖ ≤ 1) (h2 : ‖(zGram Y)⁻¹‖ ≤ Real.exp b) :
    ‖zLog (dressed K Y)‖ ≤ ‖K‖ + b := by
  have he : exp (zLog (dressed K Y)) = zGram (dressed K Y) :=
    CFC.exp_log _ (zGram_pos (dressed_unit hk hy))
  have hf : exp (-zLog (dressed K Y)) = (zGram (dressed K Y))⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    rw [← he]
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (zLog (dressed K Y))).neg_left,neg_add_cancel,exp_zero]
  have hs : zGram (dressed K Y) = boltz (1/2) K * zGram Y * boltz (1/2) K := by
    rw [zGram,dressed,conjTranspose_mul,(boltz_herm hk _).eq,zGram]
    simp only [mul_assoc]
  apply log_two_sides (zLog_herm _) (by positivity)
  · rw [he,hs]
    exact sandwich_size (half_norm hk).1 (h1.trans (Real.one_le_exp hb))
  · rw [hf,hs,Matrix.mul_inv_rev,Matrix.mul_inv_rev,← mul_assoc]
    exact sandwich_size (half_norm hk).2 h2

end TwoD.B

