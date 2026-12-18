import LaneB.Exchange
import LaneB.Weights
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


def both (X : Alg d) : Twin d := X ⊗ₖ (1 : Alg d) + (1 : Alg d) ⊗ₖ X

theorem both_herm {X : Alg d} (h : X.IsHermitian) : (both X).IsHermitian := by
  simp only [IsHermitian,both,conjTranspose_add,conjTranspose_kronecker,h.eq,conjTranspose_one]

theorem exchanged_herm (s : Finset S) {X : Twin d} (h : X.IsHermitian) :
    (siteSwap d s * X * siteSwap d s).IsHermitian := by
  simp only [IsHermitian,conjTranspose_mul,h.eq,exchange_adj,mul_assoc]

theorem exchange_boltz (s : Finset S) (K : Twin d) (t : ℝ) :
    boltz t (siteSwap d s * K * siteSwap d s) =
    siteSwap d s * boltz t K * siteSwap d s := by
  have h := Matrix.exp_conj (siteSwap d s) (-t • K)
    (IsUnit.of_mul_eq_one _ (exchange_sq d s))
  rw [unitary_inv (exchange_unitary d s),exchange_adj] at h
  simpa only [boltz,smul_mul_assoc,mul_smul_comm] using h

theorem exchange_G (s : Finset S) (K : Twin d) (t : ℝ) :
    G t (siteSwap d s * K * siteSwap d s) = siteSwap d s * G t K * siteSwap d s := by
  have e : partition t (siteSwap d s * K * siteSwap d s) = partition t K := by
    rw [partition,exchange_boltz,trace_mul_comm,← mul_assoc,exchange_sq,one_mul,partition]
  rw [G,e,exchange_boltz,G,mul_smul_comm,smul_mul_assoc]

theorem both_boltz (K : Alg d) (t : ℝ) :
    boltz t (both K) = boltz t K ⊗ₖ boltz t K := by
  let U := siteSwap d Finset.univ
  have e : boltz t (K ⊗ₖ (1 : Alg d)) = boltz t K ⊗ₖ (1 : Alg d) :=
    (lift_boltz K t).symm
  have f : boltz t ((1 : Alg d) ⊗ₖ K) = (1 : Alg d) ⊗ₖ boltz t K := by
    rw [← exchange_all d K 1,exchange_boltz,e,exchange_all]
  have hc : Commute (K ⊗ₖ (1 : Alg d)) ((1 : Alg d) ⊗ₖ K) := by
    show _ * _ = _ * _
    rw [← mul_kronecker_mul,← mul_kronecker_mul,mul_one,one_mul]
  rw [both,boltz,smul_add,Matrix.exp_add_of_commute _ _ ((hc.smul_left (-t)).smul_right (-t))]
  change boltz t _ * boltz t _ = _
  rw [e,f,← mul_kronecker_mul,mul_one,one_mul]

theorem both_G {K : Alg d} (hk : K.IsHermitian) (t : ℝ) :
    G t (both K) = G t K ⊗ₖ G t K := by
  let := config_ne d
  have h := partition_pos hk t
  have he : partition t (both K) = partition t K ^ 2 := by
    rw [partition,both_boltz,trace_kronecker,Complex.mul_re,
      (Complex.pos_iff.mp (boltz_pd hk t).trace_pos).2.symm,zero_mul,sub_zero,partition,pow_two]
  rw [G,he,Real.sqrt_sq h.le,G,both_boltz,smul_kronecker,kronecker_smul,smul_smul,
    ← mul_inv,Real.mul_self_sqrt h.le]

theorem both_kick (K X Y : Alg d) (t : ℝ) :
    kick (both K) t (X ⊗ₖ Y) = kick K t X ⊗ₖ kick K t Y := by
  rw [kick,both_boltz,both_boltz,← mul_kronecker_mul,← mul_kronecker_mul,kick,kick]

theorem kron_bound (A B : Alg d) : ‖A ⊗ₖ B‖ ≤ ‖A‖*‖B‖ := by
  have e : A ⊗ₖ B = liftR (Config d) A * ((1 : Alg d) ⊗ₖ B) := by
    rw [liftR,← mul_kronecker_mul,mul_one,one_mul]
  rw [e]
  apply (norm_mul_le _ _).trans
  refine mul_le_mul (lift_norm A) ?_ (norm_nonneg _) (norm_nonneg _)
  rw [← exchange_all d B 1]
  have hu := unitary_bound (exchange_unitary d Finset.univ)
  exact (norm_mul_le _ _).trans ((mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul hu (lift_norm B) (norm_nonneg _) zero_le_one))
    hu (norm_nonneg _) (by positivity)).trans (by simp))

theorem hs_tensor (A : Op ι) (B : Op κ) : hs (A ⊗ₖ B) = hs A * hs B := by
  unfold hs
  rw [hs_entries,hs_entries,hs_entries,← Real.sqrt_mul (by positivity)]
  congr 1
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_prod_type,kroneckerMap_apply,norm_mul,mul_pow,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]


end TwoD.B
