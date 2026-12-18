import LaneB.RelativeTensor
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


def recordRate (m : ℕ) (ε : ℝ) := (m:ℝ) * 2^(m-1) * ε

def coefficientCost (m : ℕ) := 1 + ((m:ℝ)+1)*2^m

def RecordBound (m : ℕ) (ε : ℝ) (T X Y : Op ι) :=
  0 ≤ T ∧ 0 ≤ X ∧ 0 ≤ Y ∧ X ≤ ((2:ℝ)^m) • T ∧ Y ≤ ((2:ℝ)^m) • T ∧
    RelErr (recordRate m ε) T X Y

theorem record_zero (ε : ℝ) (T : Op ι) (ht : 0 ≤ T) : RecordBound 0 ε T T T := by
  simp [RecordBound,recordRate,RelErr,ht]

theorem record_one {T X Y : Op ι} {ε : ℝ} (ht : 0 ≤ T) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hx' : X ≤ (2:ℝ) • T) (hy' : Y ≤ (2:ℝ) • T) (h : RelErr ε T X Y) :
    RecordBound 1 ε T X Y := by
  simpa [RecordBound,recordRate,ht,hx,hy,hx',hy'] using h

theorem record_rate_step (m : ℕ) (ε : ℝ) :
    recordRate m ε * 2 + (2:ℝ)^m * recordRate 1 ε = recordRate (m+1) ε := by
  cases m with
  | zero => simp [recordRate]
  | succ m =>
    simp only [recordRate,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
    norm_num
    ring

theorem tensor_double {m : ℕ} {T A : Op ι} {U B : Op κ}
    (ht : 0 ≤ T) (hb : 0 ≤ B) (ha : A ≤ ((2:ℝ)^m) • T) (hb' : B ≤ ((2:ℝ)^1) • U) :
    A ⊗ₖ B ≤ ((2:ℝ)^(m+1)) • (T ⊗ₖ U) := by
  apply (kron_mono_left ha hb).trans
  apply (kron_mono_right (smul_nonneg (by positivity) ht) hb').trans_eq
  rw [smul_kronecker,kronecker_smul,smul_smul,← pow_add]

theorem record_join {m : ℕ} {ε : ℝ} (he : 0 ≤ ε) {T X Y : Op ι} {U A B : Op κ}
    (h : RecordBound m ε T X Y) (k : RecordBound 1 ε U A B) :
    RecordBound (m+1) ε (T ⊗ₖ U) (X ⊗ₖ A) (Y ⊗ₖ B) := by
  obtain ⟨ht,hx,hy,hx',hy',h1⟩ := h
  obtain ⟨hu,ha,hb,ha',hb',h2⟩ := k
  refine ⟨(ht.posSemidef.kronecker hu.posSemidef).nonneg,
    (hx.posSemidef.kronecker ha.posSemidef).nonneg,(hy.posSemidef.kronecker hb.posSemidef).nonneg,
    tensor_double ht ha hx' ha',tensor_double ht hb hy' hb',?_⟩
  rw [← record_rate_step]
  rw [pow_one] at ha'
  exact rel_triangle (rel_tensor_left (by unfold recordRate; positivity) ht h1 ha ha')
    (rel_tensor_right (by unfold recordRate; positivity) hu h2 hy hy')

theorem coefficient_valid {m : ℕ} {δ : ℝ} (hd : 0 ≤ δ) (hs : coefficientCost m * δ ≤ 1)
    {bs : List Bool} (hb : bs.length ≤ m) {T E : Op ι} (ht : 0 ≤ T)
    (he : Close δ (T+E) T) :
    0 ≤ T + recordCoeff m bs • E ∧ T + recordCoeff m bs • E ≤ (2:ℝ) • T := by
  have h := signed_error T E δ (recordCoeff m bs) he
  have h1 := (mul_le_mul_of_nonneg_right (record_bound m bs hb) hd).trans hs
  rw [Close,psd_iff,psd_iff] at h
  exact ⟨(smul_nonneg (sub_nonneg.mpr h1) ht).trans h.1,
    h.2.trans (smul_le_smul_of_nonneg_right (by linarith) ht)⟩

theorem coefficient_error {m : ℕ} {δ : ℝ} (hd : 0 ≤ δ) {bs : List Bool} (hb : bs.length ≤ m)
    {T E : Op ι} (ht : 0 ≤ T) (he : Close δ (T+E) T) :
    RelErr (coefficientCost m*δ) T (T + recordCoeff m bs • E) T :=
  rel_weaken ht (mul_le_mul_of_nonneg_right (record_bound m bs hb) hd)
    (rel_close.mpr (signed_error _ _ _ _ he))


end TwoD.B
