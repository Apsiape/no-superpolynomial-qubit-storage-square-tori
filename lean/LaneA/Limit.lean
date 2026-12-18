import LaneA.Bell
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 300000


/-- Pauli multiplication has the reversed sign on the transposed reference. -/
def curl (A : Axis → Op ι) (i : Axis) : Op ι :=
  (-Complex.I) • bracket (A (i+1)) (A (i+2))

theorem pauli_self (i : Axis) : (pauli i)ᵀ * (pauli i)ᵀ = 1 := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [pauli, Matrix.mul_apply,Bit,Fin.sum_univ_two,Complex.I_mul_I]

theorem pauli_next (i : Axis) :
    (pauli (i+1))ᵀ * (pauli (i+2))ᵀ = (-Complex.I) • (pauli i)ᵀ ∧
    (pauli (i+2))ᵀ * (pauli (i+1))ᵀ = Complex.I • (pauli i)ᵀ := by
  fin_cases i <;> constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    norm_num [pauli,Axis,Fin.reduceFinMk, Matrix.mul_apply,Bit,Fin.sum_univ_two,Complex.I_mul_I]

def component (A : Axis → Op ι) (i : Axis) := A i ⊗ₖ (pauli i)ᵀ

theorem diag_prod (A : Axis → Op ι) (i : Axis) :
    component A i * component A i = iso (A i * A i) := by
  rw [component,← mul_kronecker_mul,pauli_self,iso]

theorem cross_prod (A : Axis → Op ι) (i : Axis) :
    component A (i+1) * component A (i+2) + component A (i+2) * component A (i+1) =
    component (curl A) i := by
  unfold component curl bracket
  rw [← mul_kronecker_mul,← mul_kronecker_mul,(pauli_next i).1,(pauli_next i).2,
    kronecker_smul,kronecker_smul,smul_kronecker]
  have he (X Y : Op ι) (P : Op Bit) : (X-Y) ⊗ₖ P = X ⊗ₖ P - Y ⊗ₖ P := by
    ext; simp [sub_mul]
  rw [he,smul_sub,neg_smul,neg_smul,sub_neg_eq_add]

theorem spin_square (A : Axis → Op ι) :
    spin A * spin A = iso (∑ i, A i * A i) + spin (curl A) := by
  have hdiag : iso (∑ i, A i * A i) = ∑ i, component A i * component A i := by
    simp only [diag_prod,iso,Axis,Fin.sum_univ_three,add_kronecker]
  rw [hdiag]
  change (∑ i, component A i) * (∑ i, component A i) = _ + ∑ i, component (curl A) i
  simp only [← cross_prod A, Axis, Fin.sum_univ_three,add_mul,mul_add]
  rw [show (0:Fin 3)+1=1 by rfl,show (0:Fin 3)+2=2 by rfl,show (1:Fin 3)+1=2 by rfl,
    show (1:Fin 3)+2=0 by rfl,show (2:Fin 3)+1=0 by rfl,show (2:Fin 3)+2=1 by rfl]
  abel

theorem spin_iso (A : Axis → Op ι) (Z : Op ι) :
    spin A * iso Z = spin (fun i => A i * Z) := by
  simp only [spin,iso,Matrix.sum_mul,← mul_kronecker_mul,mul_one]

theorem spin_product (W : Op ι) (A C : Axis → Op ι) :
    pair W (spin A * spin C) 1 = ∑ i, (trace (W * A i * (C i * W))).re := by
  rw [pair,mul_one,joint_sandwich,trace_smul,smul_eq_mul]
  simp only [spin,Matrix.sum_mul,Matrix.mul_sum,← mul_kronecker_mul,one_mul,mul_one,
    trace_sum,trace_kronecker,pauli_inner,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  rw [Finset.mul_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc]
  congr 1
  ring

theorem pauli_tests {Q : Op ι} (hQ : Q.IsHermitian)
    (hX : (1+Q).PosSemidef) :
    ((1-Q)*(1+Q)*(1-Q)).PosSemidef ∧ ((1-Q)*(1-Q)).PosSemidef := by
  constructor
  · have hp := hX.mul_mul_conjTranspose_same (1-Q)
    rw [conjTranspose_sub,conjTranspose_one,hQ.eq] at hp
    exact hp
  · have hp := posSemidef_conjTranspose_mul_self (1-Q)
    rw [conjTranspose_sub,conjTranspose_one,hQ.eq] at hp
    exact hp


theorem corr_ineq {W : Op ι} {A : Axis → Op ι} (hw : W.IsHermitian) (hn : hsSq W = 1)
    (ha : ∀ i, HC (A i)) (hx : (1+spin A).PosSemidef) (R : Channel ι Bit) :
    2 * pair W (spin A) (spin (obs R)) ≤ 2 +
      (∑ i, (trace (W * A i * (curl A i * W))).re) +
      (∑ i, (trace (W * curl A i * W * obs R i)).re) := by
  let Q := spin A
  obtain ⟨hp,hq⟩ := pauli_tests (spin_herm (fun i => (ha i).1)) hx
  have h1 := pair_positive hw hp (PosSemidef.one : (1 : Op (ι × Bit)).PosSemidef)
  have h2 := pair_positive hw hq (reader_positive R)
  have e1 : (1-Q)*(1+Q)*(1-Q) = 1-Q-Q*Q + Q*(Q*Q) := by noncomm_ring
  have e2 : (1-Q)*(1-Q) = 1-Q-Q+Q*Q := by noncomm_ring
  rw [e1,pair_add_left,pair_sub_left,pair_sub_left,pair_unit hw hn,(pair_cross W A).2] at h1
  rw [e2,pair_add_right,pair_add_left,pair_sub_left,pair_sub_left,pair_add_left,
      pair_sub_left,pair_sub_left,pair_unit hw hn,(pair_cross W A).2,(pair_cross W _).1] at h2
  have h3 : pair W (Q*(Q*Q)) 1 = ∑ i, (trace (W * A i * (curl A i * W))).re := by
    unfold Q
    rw [spin_square,mul_add,spin_iso,pair_add_left,(pair_cross W _).2,zero_add,spin_product]
  have h4 : pair W (Q*Q) (spin (obs R)) = ∑ i, (trace (W * curl A i * W * obs R i)).re := by
    unfold Q
    rw [spin_square,pair_add_left,pair_iso,zero_add,pair_spin]
  rw [← h3, ← h4]
  change 2 * pair W Q _ ≤ _
  linarith only [h1,h2]

theorem trace_right (U V : Op ι) : (trace (U*V)).re ≤ hs U * hs V := by
  have h := trace_cs Uᴴ V
  rw [conjTranspose_conjTranspose,hs_adj] at h
  exact (Complex.re_le_norm _).trans h

theorem classical_bound {W : Op ι} (hw : W.IsHermitian) (hn : hsSq W = 1)
    {E : Channel Bit ι} {X A} (h : Ratio W E X A)
    {ε : ℝ} (hc : ∀ i j, rightNorm W (bracket (A i) (A j)) ≤ ε)
    (R : Channel ι Bit) : score E id R ≤ 1/2 + 3*ε/4 := by
  have ha := h.2.2.2.2.1
  have hx : (1+spin A).PosSemidef := (show X = 1+spin A from h.2.2.2.1) ▸ h.2.1
  have hW : hs W = 1 := by simp [hs,hn]
  have hC (i : Axis) : hs (curl A i * W) ≤ ε := by
    rw [curl,smul_mul_assoc,hs_smul,norm_neg,Complex.norm_I,one_mul]
    exact hc _ _
  have h1 (i : Axis) : (trace (W * A i * (curl A i * W))).re ≤ ε := by
    refine (trace_right _ _).trans ?_
    have hi := hs_right W (A i)
    rw [hW,one_mul] at hi
    exact (mul_le_mul_of_nonneg_right (hi.trans (ha i).2) (hs_nn _)).trans
      ((one_mul _).le.trans (hC i))
  have h2 (i : Axis) : (trace (W * curl A i * W * obs R i)).re ≤ ε := by
    rw [mul_assoc W, trace_mul_cycle]
    refine (trace_right _ _).trans ?_
    have hi := hs_left (obs R i) W
    rw [hW,mul_one] at hi
    exact (mul_le_mul_of_nonneg_right (hi.trans ((reader_bound R).1 i).2) (hs_nn _)).trans
      ((one_mul _).le.trans (hC i))
  have he := pair_bell W h R
  rw [pair_add_left,pair_add_right,pair_add_right,pair_unit hw hn,
    (pair_cross W _).1,(pair_cross W _).2] at he
  have hb := corr_ineq hw hn ha hx R
  rw [Fin.sum_univ_three,Fin.sum_univ_three] at hb
  linarith only [he,hb,h1 0,h1 1,h1 2,h2 0,h2 1,h2 2]

theorem hats : ClassicalLimit := by
  intro δ hδ
  refine ⟨δ,hδ,fun ι _ _ W hw hn E X A _ h _ hc R => ?_⟩
  exact (classical_bound hw.isHermitian hn h hc R).trans_lt (by linarith)

end TwoD.A
