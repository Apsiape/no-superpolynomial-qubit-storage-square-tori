import LaneA.Cone
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000


def spin (A : Axis → Op ι) : Op (ι × Bit) := ∑ i, A i ⊗ₖ (pauli i)ᵀ

theorem pauli_herm (i : Axis) : (pauli i).IsHermitian := by
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [pauli]

theorem pauli_trans_herm (i : Axis) : ((pauli i)ᵀ).IsHermitian := by
  ext a b
  exact congrArg (fun X : Op Bit => X b a) (pauli_herm i).eq

theorem pauli_trace (i : Axis) : trace (pauli i)ᵀ = 0 := by
  fin_cases i <;> simp [pauli,trace,Fin.sum_univ_two,Bit]

theorem pauli_inner (i j : Axis) :
    trace ((pauli i)ᵀ * (pauli j)ᵀ) = if i = j then 2 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [pauli,trace,Matrix.mul_apply,Fin.sum_univ_two,Bit,Complex.I_mul_I]

theorem bell_expand : (4:ℂ) • bell = 1 + spin pauli := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [spin,pauli,Axis,Fin.sum_univ_three,Matrix.one_apply,bell,Complex.I_mul_I]

theorem bell_herm : bell.IsHermitian := by
  ext i j
  simp [map_ofNat,bell, apply_ite (starRingEnd ℂ), and_comm]

theorem bell_idem : bell * bell = bell := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Bit, Fin.sum_univ_two,bell]
  split_ifs <;> norm_num <;> tauto

theorem bell_psd : bell.PosSemidef := by
  simpa only [bell_herm.eq,bell_idem] using posSemidef_conjTranspose_mul_self bell

theorem bell_le : ((1 : Op (Bit × Bit)) - bell).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (1-bell)
  rw [conjTranspose_sub,conjTranspose_one,bell_herm.eq,sub_mul,one_mul,mul_sub,mul_one,bell_idem,sub_self,sub_zero] at h
  exact h

theorem spin_herm {A : Axis → Op ι} (ha : ∀ i, (A i).IsHermitian) :
    (spin A).IsHermitian := by
  simp only [spin,IsHermitian,conjTranspose_sum,conjTranspose_kronecker,
    fun i => (ha i).eq,fun i => (pauli_trans_herm i).eq]

theorem pauli_bloch (v : Axis → ℝ) (hv : ∑ i, v i ^ 2 = 1) :
    let P := ∑ i, v i • pauli i
    P.IsHermitian ∧ P * P = 1 := by
  constructor
  · simp only [IsHermitian,conjTranspose_sum,conjTranspose_smul,star_trivial,
      fun i => (pauli_herm i).eq]
  · have he := congrArg Complex.ofReal hv
    simp only [Axis,Fin.sum_univ_three,Complex.ofReal_add,Complex.ofReal_pow,Complex.ofReal_one] at he
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Axis, Bit, pauli, Fin.sum_univ_three, Fin.sum_univ_two,Matrix.mul_apply,
        Complex.real_smul] <;>
      first | ring1 | linear_combination (norm := ring) he - (v 1 : ℂ)^2 * Complex.I_sq

theorem hc_bounds (X : Op ι) (hp : (1+X).PosSemidef) (hm : (1-X).PosSemidef) : HC X := by
  have h0 := hp.isHermitian.eq
  rw [conjTranspose_add,conjTranspose_one] at h0
  have hx : X.IsHermitian := add_left_cancel h0
  have h1 : -1 ≤ X := by
    rw [Matrix.le_iff, sub_neg_eq_add, add_comm]
    exact hp
  have h2 : X ≤ 1 := Matrix.le_iff.mpr hm
  refine ⟨hx, (IsSelfAdjoint.norm_le_max_of_le_of_le h1 h2 hx.isSelfAdjoint).trans ?_⟩
  cases isEmpty_or_nonempty ι with
  | inl h => simp [Subsingleton.elim (1 : Op ι) 0]
  | inr h => simp

theorem refl_psd {P : Op ι} (hh : P.IsHermitian) (hs : P * P = 1) :
    (1+P).PosSemidef ∧ (1-P).PosSemidef := by
  have h1 := (posSemidef_conjTranspose_mul_self (1+P)).smul (show (0:ℝ) ≤ 2⁻¹ by norm_num)
  have h2 := (posSemidef_conjTranspose_mul_self (1-P)).smul (show (0:ℝ) ≤ 2⁻¹ by norm_num)
  rw [conjTranspose_add,conjTranspose_one,hh.eq,add_mul,one_mul,mul_add,mul_one,hs,
    add_comm P 1,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at h1
  rw [conjTranspose_sub,conjTranspose_one,hh.eq,sub_mul,one_mul,mul_sub,mul_one,hs,
    ← neg_sub 1 P,sub_neg_eq_add,← two_smul ℝ,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)] at h2
  exact ⟨h1,h2⟩


def CPMap (T : Op ι →ₗ[ℂ] Op κ) : Prop :=
  ∀ X : Op (ι × Bit), X.PosSemidef → (withRef T X).PosSemidef

def liftRef (T : Op ι →ₗ[ℂ] Op κ) : Op (ι × Bit) →ₗ[ℂ] Op (κ × Bit) where
  toFun := withRef T
  map_add' := by
    intro X Y
    ext i j
    exact congrArg (fun Z : Op κ => Z i.1 j.1)
      (map_add T (block X i.2 j.2) (block Y i.2 j.2))
  map_smul' := by
    intro c X
    ext i j
    exact congrArg (fun Z : Op κ => Z i.1 j.1) (map_smul T c (block X i.2 j.2))

theorem lift_tensor (T : Op ι →ₗ[ℂ] Op κ) (X : Op ι) (Y : Op Bit) :
    liftRef T (X ⊗ₖ Y) = T X ⊗ₖ Y := by
  ext ⟨a,i⟩ ⟨b,j⟩
  have he : block (X ⊗ₖ Y) i j = Y i j • X := by ext; simp [block,mul_comm]
  change T (block _ i j) a b = T X a b * Y i j
  rw [he,map_smul]
  simp [mul_comm]

theorem lift_one (T : Op ι →ₗ[ℂ] Op κ) (ht : T 1 = 1) : liftRef T 1 = 1 := by
  simpa only [ht,one_kronecker_one] using lift_tensor T 1 1

theorem lift_spin (T : Op ι →ₗ[ℂ] Op κ) (A : Axis → Op ι) :
    liftRef T (spin A) = spin (fun i => T (A i)) := by
  simp only [spin,map_sum,lift_tensor]

theorem lifted_bell (T : Op Bit →ₗ[ℂ] Op ι) (ht : T 1 = 1) :
    (4:ℂ) • liftRef T bell = 1 + spin (fun i => T (pauli i)) := by
  rw [← map_smul,bell_expand,map_add,lift_one T ht,lift_spin]

theorem bloch_map (T : Op Bit →ₗ[ℂ] Op ι) (ht : T 1 = 1)
    (hp : ∀ P, P.PosSemidef → (T P).PosSemidef) :
    (∀ i, HC (T (pauli i))) ∧ VectorBound (fun i => T (pauli i)) := by
  have h (v : Axis → ℝ) (hv : ∑ i, v i ^ 2 = 1) : HC (∑ i, v i • T (pauli i)) := by
    have he := pauli_bloch v hv
    obtain ⟨h1,h2⟩ := refl_psd he.1 he.2
    have h3 := hp _ h1
    have h4 := hp _ h2
    simp only [map_add,map_sub,map_sum,ht,← Complex.coe_smul,map_smul] at h3 h4
    simp only [← Complex.coe_smul]
    exact hc_bounds _ h3 h4
  refine ⟨fun i => ?_,fun v hv => (h v hv).2⟩
  simpa using h (fun j => if j = i then 1 else 0) (by simp)


def krausSum {τ : Type} [Fintype τ] (K : τ → Matrix κ ι ℂ) : Op ι →ₗ[ℂ] Op κ where
  toFun := fun X => ∑ i, K i * X * (K i)ᴴ
  map_add' := by intros; simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem kraus_psd {τ : Type} [Fintype τ] (K : τ → Matrix κ ι ℂ)
    (X : Op ι) (hx : X.PosSemidef) : (krausSum K X).PosSemidef :=
  nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun i _ =>
    (hx.mul_mul_conjTranspose_same (K i)).nonneg)

theorem tensor_block (K : Matrix κ ι ℂ) (X : Op (ι × Bit)) (a b : Bit) :
    block ((K ⊗ₖ (1 : Op Bit)) * X * (K ⊗ₖ (1 : Op Bit))ᴴ) a b =
      K * block X a b * Kᴴ := by
  rw [conjTranspose_kronecker,conjTranspose_one]
  ext i j
  simp [block,Matrix.mul_apply,Fintype.sum_prod_type,Matrix.one_apply]

theorem lift_kraus {τ : Type} [Fintype τ] (K : τ → Matrix κ ι ℂ) (X : Op (ι × Bit)) :
    liftRef (krausSum K) X = krausSum (fun i => K i ⊗ₖ (1 : Op Bit)) X := by
  ext ⟨i,a⟩ ⟨j,b⟩
  change (∑ k, K k * block X a b * (K k)ᴴ) i j =
    block (∑ k, (K k ⊗ₖ (1 : Op Bit)) * X * (K k ⊗ₖ (1 : Op Bit))ᴴ) a b i j
  simp only [block_sum_aux,tensor_block]

theorem kraus_cp {τ : Type} [Fintype τ] (K : τ → Matrix κ ι ℂ) : CPMap (krausSum K) := by
  intro X hx
  change (liftRef (krausSum K) X).PosSemidef
  rw [lift_kraus]
  exact kraus_psd _ X hx

end TwoD.A
