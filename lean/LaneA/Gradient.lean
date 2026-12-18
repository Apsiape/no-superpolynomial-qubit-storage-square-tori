import LaneA.Storage
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000


theorem spin_hs (B : Axis → Op ι) :
    hsSq (spin B) = 2 * ∑ i, hsSq (B i) := by
  simp only [hsSq,spin,conjTranspose_sum,conjTranspose_kronecker,
    fun i => (pauli_trans_herm i).eq,Matrix.sum_mul,
    ← mul_kronecker_mul,trace_sum,trace_kronecker,pauli_inner,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Complex.re_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

theorem spin_comm (B : Axis → Op ι) (Y : Op ι) :
    bracket (iso Y) (1 + spin B) = spin (fun i => bracket Y (B i)) := by
  rw [bracket,mul_add,add_mul,mul_one,one_mul,add_sub_add_left_eq_sub]
  have he (X Z : Op ι) (P : Op Bit) : (X-Z) ⊗ₖ P = X ⊗ₖ P - Z ⊗ₖ P := by
    ext; simp [sub_mul]
  simp only [spin,iso,bracket,he,Matrix.mul_sum,Matrix.sum_mul,← mul_kronecker_mul,
    one_mul,mul_one,Finset.sum_sub_distrib]

theorem spin_weighted (W : Op ι) (B : Axis → Op ι) :
    hsSq (spin B * jointG W) = ∑ i, hsSq (B i * W) := by
  have he : jointG W = (Real.sqrt 2)⁻¹ • iso W := kronecker_smul _ _ _
  rw [he,mul_smul_comm,spin_iso,← hs_sq,hs_real_smul,mul_pow,sq_abs,inv_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),hs_sq,spin_hs]
  ring

theorem joint_grad (F : Tests d) (W : Alg d) (A : Axis → Alg d) :
    jointGrad F W (1 + spin A) = ∑ i, grad F W (A i) := by
  rw [jointGrad]
  have he (x : S) (a : Labels d x) : letter F x a ⊗ₖ (1 : Op Bit) = iso (letter F x a) := rfl
  simp_rw [he,spin_comm,spin_weighted]
  unfold grad
  rw [Finset.sum_comm (γ := Axis)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem grad_ratio (F : Tests d) (W : Alg d) {E : Channel Bit (Config d)} {X A}
    (h : Ratio W E X A) : jointGrad F W X = ∑ i, grad F W (A i) := by
  rw [show X = 1 + spin A from h.2.2.2.1,joint_grad]

end TwoD.A

