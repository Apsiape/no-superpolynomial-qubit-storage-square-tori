import LaneJ.TreeRates
import LaneJ.Subtract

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


def moment (u : ℝ) (k m : ℕ) (f : ℕ → Alg d) :=
  ∑ i ∈ Finset.range (m+1), exp (u*(stride k i:ℝ)) • f i

theorem moment_top
    {f : ℕ → Alg d} (hm : ∀ i, f i ≤ (2*(c*prob m i)) • (1:Alg d))
    (h : 2*c*(∑ i ∈ Finset.range (m+1), prob m i * exp (u*(stride k i:ℝ))) ≤ a) :
    moment u k m f ≤ a • (1:Alg d) := by
  apply le_trans _ (scale_m h zero_le_one)
  rw [Finset.mul_sum,Finset.sum_smul]
  apply Finset.sum_le_sum
  intro i _
  apply (mono_m (exp_pos _).le (hm i)).trans_eq
  rw [smul_smul]
  congr 1
  ring

theorem moment_slow {f : ℕ → Alg d} {C : ℝ}
    (hm : ∀ i, f i ≤ (2*(1*prob m i)) • (1:Alg d))
    (hc : 0 ≤ C) (hk : 1 ≤ k)
    (hs : guaranteed C k • (1:Alg d) + ∑ i ∈ Finset.range (m+1), f i ≤ 1) :
    moment (slowRate C k) k m f ≤ 1 := by
  let w (i : ℕ) := exp (slowRate C k*(stride k i:ℝ))
  have hh (i) : 0 ≤ w i - 1 :=
    sub_nonneg.mpr (one_le_exp_iff.mpr (mul_nonneg (slow_pos C k) (by positivity)))
  have he (i) : w i • f i = (w i-1) • f i + f i := by rw [sub_smul,one_smul]; abel
  change ∑ i ∈ Finset.range (m+1), w i • f i ≤ _
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  apply le_trans _ hs
  refine add_le_add ?_ le_rfl
  have hmom := early_moment hk (show 0 < guaranteed C k from exp_pos _) (guaranteed_le hc k) rfl m
  apply le_trans _ (scale_m hmom zero_le_one)
  rw [Finset.mul_sum,Finset.sum_smul]
  apply Finset.sum_le_sum
  intro i _
  apply (mono_m (hh i) (hm i)).trans_eq
  rw [smul_smul]
  change ((w i-1)*(2*(1*prob m i))) • (1:Alg d) = (2*(prob m i*(w i-1))) • 1
  congr 1
  ring

theorem moment_cross {f : ℕ → Alg d} (hm : ∀ i, f i ≤ (2*(1*prob m i)) • (1:Alg d))
    (hk : 16 ≤ k) : moment fastRate k m f ≤ exp k • (1:Alg d) := by
  apply moment_top hm
  rw [mul_one]
  exact (mul_le_mul_of_nonneg_left (late_moment hk m) (by norm_num : (0:ℝ) ≤ 2)).trans
    (late_weight hk).2

theorem moment_fast {f : ℕ → Alg d}
    (hm : ∀ i, f i ≤ (2*(exp (-(k:ℝ))*prob m i)) • (1:Alg d))
    (hk : 16 ≤ k) : moment fastRate k m f ≤ 1 := by
  have h := moment_top hm
    ((mul_le_mul_of_nonneg_left (late_moment hk m)
      (by positivity : 0 ≤ 2*exp (-(k:ℝ)))).trans (late_weight hk).1)
  rwa [one_smul] at h

theorem win_floor {C : ℝ} (hi : IsUnit X) (hu : ‖X⁻¹‖ ≤ exp (C*(k:ℝ))) :
    guaranteed C k • (1:Alg d) ≤ winPay C k • (X * Xᴴ) := by
  have hb := gram_bound (X⁻¹)ᴴ _ (by rwa [Matrix.l2_opNorm_conjTranspose] : ‖(X⁻¹)ᴴ‖ ≤ exp (C*k))
  rw [conjTranspose_conjTranspose] at hb
  have he := amp_mono X hb
  rw [← mul_assoc,inv_right hi,one_mul,← conjTranspose_mul,inv_right hi,
    conjTranspose_one,mul_smul_comm,mul_one,smul_mul_assoc] at he
  have hm := mono_m (show 0 ≤ guaranteed C k from (exp_pos _).le) he
  rw [smul_smul,guaranteed,← Real.exp_nat_mul,← exp_add] at hm
  push_cast at hm
  rw [show -(winExponent C+2*C)*k + 2*(C*(k:ℝ)) = -(winExponent C)*k by ring] at hm
  exact hm

end TwoD.J
