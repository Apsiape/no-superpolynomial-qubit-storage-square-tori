import LaneA.Pauli
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000


def readerMap (R : Channel ι Bit) : Op Bit →ₗ[ℂ] Op ι :=
  krausSum fun j => (R.K j)ᴴ

theorem reader_eq (R : Channel ι Bit) (Y : Op Bit) : readerMap R Y = adjAct R Y := by
  simp [readerMap,krausSum,adjAct]

theorem reader_one (R : Channel ι Bit) : readerMap R 1 = 1 := by
  simp [reader_eq,adjAct,R.tp]

def obs (R : Channel ι Bit) (i : Axis) := adjAct R (pauli i)

theorem reader_bound (R : Channel ι Bit) :
    (∀ i, HC (obs R i)) ∧ VectorBound (obs R) := by
  simpa only [reader_eq,obs] using! bloch_map _ (reader_one R) (kraus_psd _)

theorem reader_effect (R : Channel ι Bit) :
    (4:ℂ) • liftRef (readerMap R) bell = 1 + spin (obs R) := by
  simpa only [reader_eq,obs] using! lifted_bell _ (reader_one R)

theorem reader_positive (R : Channel ι Bit) : (1 + spin (obs R)).PosSemidef := by
  rw [← reader_effect]
  exact (cp_ratio _ (reader_one R) (kraus_cp _)).1

theorem lift_dual (R : Channel ι Bit) (X : Op (ι × Bit)) :
    trace (bell * withRef R.act X) = trace (X * liftRef (readerMap R) bell) := by
  change trace (bell * liftRef (krausSum R.K) X) = _
  rw [readerMap,lift_kraus,lift_kraus]
  simp only [krausSum,LinearMap.coe_mk, AddHom.coe_mk,Matrix.mul_sum,trace_sum,
    conjTranspose_kronecker,conjTranspose_conjTranspose,conjTranspose_one]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc,trace_mul_comm]
  simp only [Matrix.mul_assoc]

def pair (W : Op ι) (X Y : Op (ι × Bit)) := (trace (jointG W * X * jointG W * Y)).re

theorem pair_positive {W : Op ι} (hw : W.IsHermitian) {X Y : Op (ι × Bit)}
    (hx : X.PosSemidef) (hy : Y.PosSemidef) : 0 ≤ pair W X Y := by
  have hw' : (jointG W)ᴴ = jointG W := by
    simp only [jointG,conjTranspose_kronecker,conjTranspose_smul,star_trivial,hw.eq,
      conjTranspose_one]
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hy.nonneg
  have hp := (hx.mul_mul_conjTranspose_same (jointG W)).mul_mul_conjTranspose_same A
  rw [hw'] at hp
  rw [pair,hA,star_eq_conjTranspose,← mul_assoc,trace_mul_cycle]
  exact (Complex.nonneg_iff.mp hp.trace_nonneg).1

theorem pair_bell (W : Op ι) {E : Channel Bit ι} {X A} (h : Ratio W E X A)
    (R : Channel ι Bit) :
    pair W (1 + spin A) (1 + spin (obs R)) = 4 * score E id R := by
  rw [pair,← show X = 1 + spin A from h.2.2.2.1,← h.1,← reader_effect,mul_smul_comm,trace_smul,smul_eq_mul]
  have he : withRef (R.act ∘ id ∘ E.act) bell = withRef R.act (withRef E.act bell) := rfl
  rw [score,he,lift_dual]
  simp

theorem pair_add_left (W : Op ι) (X Y Z : Op (ι × Bit)) :
    pair W (X+Y) Z = pair W X Z + pair W Y Z := by simp [pair,mul_add,add_mul]
theorem pair_add_right (W : Op ι) (X Y Z : Op (ι × Bit)) :
    pair W X (Y+Z) = pair W X Y + pair W X Z := by simp [pair,mul_add]
theorem pair_sub_left (W : Op ι) (X Y Z : Op (ι × Bit)) :
    pair W (X-Y) Z = pair W X Z - pair W Y Z := by simp [pair,mul_sub,sub_mul]

def iso (Z : Op ι) : Op (ι × Bit) := Z ⊗ₖ (1 : Op Bit)
theorem iso_one : iso (1 : Op ι) = 1 := one_kronecker_one

theorem pair_iso (W Z : Op ι) (B : Axis → Op ι) : pair W (iso Z) (spin B) = 0 := by
  simp only [pair,joint_sandwich,iso,spin,smul_mul_assoc,Matrix.mul_sum,
    ← mul_kronecker_mul,one_mul,trace_smul,trace_sum,trace_kronecker,pauli_trace,mul_zero,
    Finset.sum_const_zero,smul_zero,Complex.zero_re]

theorem pair_rev_iso (W Z : Op ι) (B : Axis → Op ι) : pair W (spin B) (iso Z) = 0 := by
  simp only [pair,joint_sandwich,iso,spin,smul_mul_assoc,Matrix.mul_sum,Matrix.sum_mul,
    ← mul_kronecker_mul,one_mul,mul_one,trace_smul,trace_sum,trace_kronecker,pauli_trace,mul_zero,
    Finset.sum_const_zero,smul_zero,Complex.zero_re]

theorem pair_spin (W : Op ι) (A B : Axis → Op ι) :
    pair W (spin A) (spin B) = ∑ i, (trace (W * A i * W * B i)).re := by
  rw [pair,joint_sandwich,smul_mul_assoc,trace_smul,smul_eq_mul]
  simp only [spin,Matrix.sum_mul,Matrix.mul_sum,← mul_kronecker_mul,one_mul,mul_one,
    trace_sum,trace_kronecker,pauli_inner,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [Finset.mul_sum,Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => by congr 1; ring

theorem pair_unit {W : Op ι} (hw : W.IsHermitian) (hn : hsSq W = 1) : pair W 1 1 = 1 := by
  rw [hsSq,hw.eq] at hn
  rw [pair,joint_sandwich,mul_one,mul_one,← mul_kronecker_mul,mul_one,trace_smul,
    trace_kronecker,smul_eq_mul,show trace (1 : Op Bit) = 2 by simp [Bit]]
  rw [show (2:ℂ)⁻¹ * (trace (W*W) * 2) = trace (W*W) by ring]
  exact hn

theorem pair_cross (W : Op ι) (A : Axis → Op ι) :
    pair W 1 (spin A) = 0 ∧ pair W (spin A) 1 = 0 := by
  simpa only [iso_one] using And.intro (pair_iso W 1 A) (pair_rev_iso W 1 A)

theorem bell_score (W : Op ι) (E : Channel Bit ι) (X : Op (ι × Bit)) (A : Axis → Op ι)
    (R : Channel ι Bit) (hw : W.IsHermitian) (hn : hsSq W = 1) (h : Ratio W E X A) :
    VectorBound (fun j => adjAct R (pauli j)) ∧
    score E id R = (1 + ∑ i, (trace (W*A i*W*adjAct R (pauli i))).re)/4 := by
  refine ⟨(reader_bound R).2,?_⟩
  have hi := pair_bell W h R
  rw [pair_add_left,pair_add_right,pair_add_right,pair_unit hw hn,
    (pair_cross W _).1,(pair_cross W _).2,pair_spin, add_zero,zero_add] at hi
  unfold obs at hi
  linarith

end TwoD.A

