import Foundation.Nested
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem test_coeff (F : Tests d) (x : S) (c : Labels d x → ℂ) (i : Labels d x) :
    trace (F.F x i * ∑ j, c j • F.F x j) = c i := by
  simp [Matrix.mul_sum, trace_sum, trace_smul, F.ortho]

theorem tests_independent (F : Tests d) (x : S) : LinearIndependent ℂ (F.F x) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  rw [← test_coeff F x c i, hc, mul_zero, trace_zero]

theorem tests_expand (F : Tests d) (x : S) (A : Op (Local d x)) :
    ∑ i, trace (F.F x i * A) • F.F x i = A := by
  have hn : Nonempty (Labels d x) := ⟨⟨0, pow_pos (d.pos x) 2⟩⟩
  have hc : Fintype.card (Labels d x) = Module.finrank ℂ (Op (Local d x)) := by
    simp [Op, Labels, Local, Module.finrank_matrix]
    exact pow_two _
  let B := basisOfLinearIndependentOfCardEqFinrank (tests_independent F x) hc
  have hb : ⇑B = F.F x := coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hex : (∑ i, B.repr A i • F.F x i) = A := by
    simpa only [hb] using B.sum_repr A
  have he (i : Labels d x) : trace (F.F x i * A) = B.repr A i := by
    have ht := test_coeff F x (fun j => B.repr A j) i
    rw [hex] at ht
    exact ht
  simp only [he]
  exact hex

theorem test_entry (F : Tests d) (x : S) (a : Labels d x) (i j : Local d x) :
    ‖F.F x a i j‖ ≤ 1 := by
  have h : hsSq (F.F x a) = 1 := by simp [hsSq, (F.herm x a).eq, F.ortho]
  rw [hs_entries] at h
  apply le_of_sq_le_sq _ one_pos.le
  rw [one_pow, ← h]
  apply le_trans (b := ∑ k, ‖F.F x a k j‖^2)
  · exact Finset.single_le_sum (f := fun k => ‖F.F x a k j‖^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  · exact Finset.single_le_sum (f := fun j => ∑ k, ‖F.F x a k j‖^2) (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)

theorem site_expand (F : Tests d) (x : S) (i j : Local d x) :
    site d x (Matrix.single i j 1) =
      ∑ a, F.F x a j i • letter F x a := by
  have he := tests_expand F x (Matrix.single i j 1)
  simp only [trace_mul_single, MulOpposite.op_one, one_smul] at he
  rw [← he]
  ext u v
  simp only [site, letter, of_apply, Matrix.sum_apply, Matrix.smul_apply]
  by_cases h : ∀ y, y ≠ x → u y = v y
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h, smul_zero, Finset.sum_const_zero]

theorem test_grad (F : Tests d) (W X : Alg d) (x : S) (j : Labels d x) :
    rightNorm W (bracket (letter F x j) X) ≤ Real.sqrt (grad F W X) := by
  apply Real.sqrt_le_sqrt
  apply le_trans (b := ∑ k, hsSq (bracket (letter F x k) X * W))
  · exact Finset.single_le_sum (f := fun k => hsSq (bracket (letter F x k) X * W)) (fun _ _ => hsSq_nonneg _) (Finset.mem_univ j)
  · exact Finset.single_le_sum (f := fun x => ∑ k, hsSq (bracket (letter F x k) X * W))
      (fun _ _ => Finset.sum_nonneg fun _ _ => hsSq_nonneg _)
      (Finset.mem_univ x)

theorem right_sum {τ : Type} (s : Finset τ) (W X : Op ι) (c : τ → ℂ) (f : τ → Op ι) :
    rightNorm W (bracket (∑ i ∈ s, c i • f i) X) ≤
    ∑ i ∈ s, ‖c i‖ * rightNorm W (bracket (f i) X) := by
  have he : bracket (∑ i ∈ s, c i • f i) X * W =
      ∑ i ∈ s, c i • (bracket (f i) X * W) := by
    simp only [bracket, Matrix.sum_mul, Matrix.mul_sum, mul_smul_comm, smul_mul_assoc,
      ← Finset.sum_sub_distrib, smul_sub, sub_mul]
  unfold rightNorm
  rw [he]
  exact (hs_sum _ _).trans_eq (Finset.sum_congr rfl fun i _ => hs_smul _ _)

theorem single_gradient (F : Tests d) (W X : Alg d) (x : S) (a c : Config d)
    (d₀ : ℕ) (hd : d.dim x ≤ d₀) :
    rightNorm W (bracket (mask {x} a c) X) ≤ (d₀:ℝ)^2 * Real.sqrt (grad F W X) := by
  rw [mask_single, site_expand F]
  apply (right_sum _ _ _ _ _).trans
  have he : (Fintype.card (Labels d x) : ℝ) ≤ (d₀:ℝ)^2 := by
    simp only [Labels, Fintype.card_fin, Nat.cast_pow]
    gcongr
  calc
    _ ≤ ∑ _ : Labels d x, 1 * Real.sqrt (grad F W X) := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul (test_entry _ _ _ _ _) (test_grad _ _ _ _ _) (hs_nn _) one_pos.le
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_mul]
      exact mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)

end TwoD
