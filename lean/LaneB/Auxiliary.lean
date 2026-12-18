import LaneB.ApplyTrial
import LaneB.RelativeTensor
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [Fintype τ] [DecidableEq τ]

def external (τ : Type) [Fintype τ] [DecidableEq τ] :
    Op ι →L[ℂ] Op (τ × ι) := LinearMap.toContinuousLinearMap {
  toFun := fun X => (1 : Op τ) ⊗ₖ X
  map_add' := fun X Y => kronecker_add _ X Y
  map_smul' := by intros;rw [kronecker_smul];rfl }

theorem external_one : external τ (1 : Op ι) = 1 := one_kronecker_one

theorem external_mul (A B : Op ι) : external τ (A*B) = external τ A * external τ B := by
  change (1:Op τ) ⊗ₖ (A*B) = ((1:Op τ) ⊗ₖ A) * ((1:Op τ) ⊗ₖ B)
  rw [← mul_kronecker_mul,mul_one]

theorem external_adj (A : Op ι) : external τ Aᴴ = (external τ A)ᴴ := by
  change (1:Op τ) ⊗ₖ Aᴴ = ((1:Op τ) ⊗ₖ A)ᴴ
  rw [conjTranspose_kronecker,conjTranspose_one]

theorem external_inv (A : Op ι) : external τ A⁻¹ = (external τ A)⁻¹ := by
  change (1:Op τ) ⊗ₖ A⁻¹ = ((1:Op τ) ⊗ₖ A)⁻¹
  rw [Matrix.inv_kronecker];simp

theorem external_unit {A : Op ι} (ha : IsUnit A) : IsUnit (external τ A) :=
  IsUnit.of_mul_eq_one _ (show external τ A * external τ A⁻¹ = 1 by
    rw [← external_mul,inv_r ha,external_one])

theorem external_unitary {A : Op ι} (ha : A ∈ unitary (Op ι)) :
    external τ A ∈ unitary (Op (τ × ι)) := by
  constructor
  · change (external τ A)ᴴ * external τ A = 1
    rw [← external_adj,← external_mul,show Aᴴ*A = 1 from ha.1,external_one]
  · change external τ A * (external τ A)ᴴ = 1
    rw [← external_adj,← external_mul,show A*Aᴴ = 1 from ha.2,external_one]

theorem external_herm {A : Op ι} (ha : A.IsHermitian) : (external τ A).IsHermitian := by
  rw [IsHermitian,← external_adj,ha.eq]

theorem external_norm (A : Op ι) : ‖external τ A‖ ≤ ‖A‖ := by
  have h := kron_mono_right (show 0 ≤ (1 : Op τ) from zero_le_one) (gram_bound A _ le_rfl)
  rw [kronecker_smul,one_kronecker_one] at h
  apply norm_of_gram _ _ (norm_nonneg _)
  rw [← external_adj,← external_mul]
  exact h

theorem external_exp (A : Op ι) : external τ (NormedSpace.exp A) =
    NormedSpace.exp (external τ A) := by
  have h := exp_map_series ((external (ι := ι) τ).restrictScalars ℝ) A
  have e (n : ℕ) : external τ (A^n) = (external τ A)^n := by
    induction n with
    | zero => rw [pow_zero,pow_zero,external_one]
    | succ n ih => rw [pow_succ,external_mul,ih,pow_succ]
  change HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • external τ (A^n))
    (external τ (NormedSpace.exp A)) at h
  simp_rw [e] at h
  have he := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (external τ A)
  rw [NormedSpace.expSeries_apply_eq'] at he
  exact h.unique he

theorem external_real (a : ℝ) (A : Op ι) : external τ (a • A) = a • external τ A :=
  map_smul ((external τ).restrictScalars ℝ) a A

theorem external_boltz (A : Op ι) (a : ℝ) :
    external τ (boltz a A) = boltz a (external τ A) := by
  rw [boltz,external_exp,external_real,boltz]

theorem external_wave (A : Op ι) (a : ℝ) :
    external τ (wave A a) = wave (external τ A) a := by
  rw [wave,external_exp,external_real,map_smul,wave]

theorem external_echo (A B : Op ι) (a : ℝ) :
    external τ (echo A B a) = echo (external τ A) (external τ B) a := by
  rw [echo,external_mul,external_wave,external_wave,echo]


end TwoD.B
