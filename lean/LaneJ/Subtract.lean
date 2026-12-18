import LaneJ.Root
import LaneJ.SplitLaw

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {s t u v : Finset S} {A B X Y : Alg d}

open Real
set_option maxHeartbeats 900000
variable {k m i : ℕ} {a c u z₀ : ℝ}


structure Letter (s : Finset S) (P : Alg d) : Prop where
  supp : Supported d s P
  unit : IsUnit P
  size : ‖P‖ ≤ 2
  invSize : ‖P⁻¹‖ ≤ 2

theorem residual_letter (ha : 0 ≤ a) (hc : 0 < c) (hs : Supported d s X)
    (hx : X.IsHermitian) (he : a*‖X‖ ≤ (1/2)*c) :
    ∃ P, Letter s (d := d) P ∧ c • (P*Pᴴ) = c • (1:Alg d) - a • X ∧
      P*Pᴴ ≤ (2:ℝ) • (1:Alg d) := by
  have ht : ‖(a/c) • X‖ ≤ 1/2 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg ha hc.le),div_mul_eq_mul_div]
    exact (div_le_iff₀ hc).mpr he
  have hh : ((a/c) • X).IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_smul,star_trivial,hx.eq]
  obtain ⟨P,hp,hi,hu,hv,hq⟩ := subtract_root (sup_smul _ hs) hh ht
  refine ⟨P,⟨hp,hi,hu,hv⟩,?_,?_⟩
  · rw [hq,smul_sub,smul_smul,mul_div_cancel₀ _ hc.ne']
  · rw [hq]
    exact (h_interval hh ht).2.trans (scale_bound (by norm_num) zero_le_one)

/- The grouped terms are indexed by offsets i = j-k. The last
   probability includes the entire tail at and above the last index. -/
def payFail (c : ℝ) (m : ℕ) (P : ℕ → Alg d) (i : ℕ) :=
  (c*prob m i) • (P i * (P i)ᴴ)

theorem subtraction (ha : 0 ≤ a) (hc : 0 < c)
    (t : ℕ → Finset S) (Z : ℕ → Alg d)
    (hs : ∀ i, Supported d (t i) (Z i)) (hh : ∀ i, (Z i).IsHermitian)
    (he : ∀ i, a*‖Z i‖ ≤ (1/2)*(c*prob m i)) :
    ∃ P : ℕ → Alg d, (∀ i, Letter (t i) (P i)) ∧
    (∀ i, payFail c m P i ≤ (2*(c*prob m i)) • (1:Alg d)) ∧
    (∑ i ∈ Finset.range (m+1), payFail c m P i) =
      c • (1:Alg d) - a • (∑ i ∈ Finset.range (m+1), Z i) := by
  have hp (i : ℕ) := mul_pos hc (prob_pos m i)
  choose P hP hj hk using fun i => residual_letter ha (hp i) (hs i) (hh i) (he i)
  refine ⟨P,hP,fun i => ?_,?_⟩
  · have ht := bound_scale (hp i).le (hk i)
    rw [smul_smul,mul_comm _ (2:ℝ)] at ht
    exact ht
  · simp only [payFail,hj,Finset.sum_sub_distrib,← Finset.sum_smul,← Finset.smul_sum,
      ← Finset.mul_sum,prob_total,mul_one]

theorem price_early (hk : 1 ≤ k) (_hc : 4 ≤ c) (ha : a+4 ≤ c)
    (he : ‖X‖ ≤ exp (a*k-4*((k:ℝ)+i))) :
    exp (-c*k)*‖X‖ ≤ (1/2)*(1*prob m i) := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  calc
    _ ≤ exp (-c*k)*exp (a*k-4*((k:ℝ)+i)) := mul_le_mul_of_nonneg_left he (exp_pos _).le
    _ ≤ exp (-4)*exp (-2*(i:ℝ)) := by
      rw [← exp_add,← exp_add,exp_le_exp]
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    _ ≤ (1/2)*((1/2)*exp (-2*(i:ℝ))) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      linarith [add_one_le_exp 4]
    _ ≤ _ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left (prob_lower ..) (by norm_num)

theorem price_late (hk : 1 ≤ k)
    (he : ‖X‖ ≤ exp (-4*(k:ℝ)-4*((k:ℝ)+i))) :
    (1-exp (-(k:ℝ)))*‖X‖ ≤ (1/2)*(exp (-(k:ℝ))*prob m i) := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  calc
    _ ≤ exp (-4*(k:ℝ)-4*((k:ℝ)+i)) :=
      (mul_le_of_le_one_left (norm_nonneg _) (by linarith [exp_pos (-(k:ℝ))])).trans he
    _ ≤ exp (-(k:ℝ))*(exp (-4)*exp (-2*(i:ℝ))) := by
      rw [← exp_add,← exp_add,exp_le_exp]
      linarith [Nat.cast_nonneg (α := ℝ) i]
    _ ≤ exp (-(k:ℝ))*((1/2)*((1/2)*exp (-2*(i:ℝ)))) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
      linarith [add_one_le_exp 4]
    _ ≤ _ := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (prob_lower ..) (exp_pos _).le) (by norm_num)

end TwoD.J
