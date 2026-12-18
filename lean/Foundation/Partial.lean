import Foundation.Invariant
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem trOut_right (X : Op (ι × κ)) (W : Op ι) :
    trOut (X * (W ⊗ₖ (1 : Op κ))) = trOut X * W := by
  ext i j
  simp [trOut, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem trOut_left (X : Op (ι × κ)) (W : Op ι) :
    trOut ((W ⊗ₖ (1 : Op κ)) * X) = W * trOut X := by
  ext i j
  simp [trOut, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem trOut_amp (K : Op ι) (A : Op (ι × κ)) :
    trOut (amp (K ⊗ₖ (1 : Op κ)) A) = amp K (trOut A) := by
  rw [amp, conjTranspose_kronecker, conjTranspose_one, trOut_right, trOut_left]
  rfl

theorem replace_block (A B : Op (ι × κ)) (h : trOut A = trOut B) (K : Op ι) :
    trOut (amp (K ⊗ₖ (1 : Op κ)) A) = trOut (amp (K ⊗ₖ (1 : Op κ)) B) := by
  rw [trOut_amp, trOut_amp, h]

def subBlock (X : Op (ι × κ)) (i j : ι) : Op κ :=
  Matrix.of fun a b => X (i,a) (j,b)

theorem trOut_sandwich (X : Op (ι × κ)) (V : Op κ) (i j : ι) :
    trOut (X * ((1 : Op ι) ⊗ₖ Vᴴ)) i j = trace (Vᴴ * subBlock X i j) := by
  rw [trace_mul_comm]
  simp [trOut, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, trace, subBlock]

theorem block_sum (X : Op (ι × κ)) :
    ∑ j, ∑ i, hsSq (subBlock X i j) = hsSq X := by
  simp only [hs_entries, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm]
  rfl

theorem trOut_hs (X : Op (ι × κ)) (V : Op κ) (hv : hsSq V = 1) :
    hs (trOut (X * ((1 : Op ι) ⊗ₖ Vᴴ))) ≤ hs X := by
  apply Real.sqrt_le_sqrt
  rw [hs_entries, ← block_sum X]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  rw [trOut_sandwich, ← hs_sq]
  have h := trace_cs V (subBlock X i j)
  rw [show hs V = 1 by simp [hs,hv], one_mul] at h
  exact pow_le_pow_left₀ (norm_nonneg _) h _

theorem partial_contraction (X : Op (ι × κ)) (W : Op ι) (V : Op κ) (hv : hsSq V = 1) :
    rightNorm W (trOut (X * ((1 : Op ι) ⊗ₖ (V * Vᴴ)))) ≤ rightNorm (W ⊗ₖ V) X := by
  have h := trOut_hs (X * (W ⊗ₖ V)) V hv
  rw [rightNorm, ← trOut_right, mul_assoc, ← mul_kronecker_mul, one_mul, mul_one]
  rw [mul_assoc, ← mul_kronecker_mul, mul_one] at h
  exact h

end TwoD
