import LaneB.Crossing
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem exp_tail_sum {q : ℝ} (hq : 1 ≤ q) (n : ℕ) :
    ∑ i ∈ Finset.range n, Real.exp (-q*i) ≤ 2 := by
  have hn : Real.exp (-q) ≤ 1/2 := by
    rw [Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp q])
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_succ,mul_add,mul_one,Real.exp_add,Nat.cast_zero,mul_zero,Real.exp_zero,
      ← Finset.sum_mul]
    nlinarith [Real.exp_pos (-q)]

theorem boundary_sum (m n : ℕ) : ∑ i ∈ Finset.range n, boundary m i ≤ 4 := by
  have h1 : ∑ i ∈ Finset.range m, boundary m i ≤ 2 := by
    apply le_trans (b := (∑ i ∈ Finset.range (m+1), Real.exp (1*i)) * Real.exp (-(m:ℝ)))
    · rw [Finset.sum_mul]
      apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_succ m)) (f := boundary m) (by intros; exact (Real.exp_pos _).le))
      apply Finset.sum_le_sum
      intro i _
      rw [boundary,← Real.exp_add,Real.exp_le_exp,one_mul,← sub_eq_add_neg]
      exact neg_le.mpr (neg_le_abs _)
    · apply (mul_le_mul_of_nonneg_right (sum_weight le_rfl m) (Real.exp_pos _).le).trans_eq
      rw [one_mul,mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
  have h2 : ∑ i ∈ Finset.range n, boundary m (m+i) ≤ 2 := by
    simpa [boundary,abs_of_nonneg] using exp_tail_sum (q := 1) le_rfl n
  apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.le_add_left n m)) (f := boundary m) (by intros; exact (Real.exp_pos _).le))
  rw [Finset.sum_range_add]
  linarith

theorem inside_sum (m n : ℕ) : ∑ i ∈ Finset.range n, inside m i ≤ m+(1:ℝ) := by
  let t := (Finset.range n).filter fun i => i ≤ m
  have ht : t ⊆ Finset.range (m+1) :=
    fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
  have hh : t.card ≤ m+1 := by simpa using Finset.card_le_card ht
  unfold inside
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact_mod_cast hh

variable {τ : Type} [Fintype τ]

def BinBound (k : τ → ℕ) (f : τ → ℝ) (C : ℝ) :=
  ∀ i, (∑ j, if k j = i then f j else 0) ≤ C

theorem bin_sum {k : τ → ℕ} {f : τ → ℝ} {C : ℝ} (hc : 0 ≤ C) (hb : BinBound k f C)
    (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) {D : ℝ}
    (hd : ∀ n, ∑ i ∈ Finset.range n, g i ≤ D) :
    (∑ j, g (k j) * f j) ≤ D * C := by
  let n := Finset.univ.sup k + 1
  have hk (j : τ) : k j ∈ Finset.range n := Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Finset.le_sup (f := k) (Finset.mem_univ _)))
  calc
    _ = ∑ i ∈ Finset.range n, g i * ∑ j, if k j = i then f j else 0 := by
      simp only [Finset.mul_sum,mul_ite,mul_zero]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp [hk j]
    _ ≤ ∑ i ∈ Finset.range n, g i * C :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb i) (hg i)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hd n) hc

theorem charge_sum {k w : τ → ℕ} {f : τ → ℝ} {C D Q : ℝ}
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hb : BinBound k f C)
    (ht : BinBound k (fun i => Real.exp ((2*Q+1)*w i) * f i) D) (m : ℕ) :
    (∑ i, charge m (k i) (w i) Q * f i) ≤ (m+1:ℝ)*C + 4*D := by
  conv_lhs => simp only [charge,add_mul (inside _ _),mul_assoc (boundary _ _),Finset.sum_add_distrib]
  exact add_le_add (bin_sum hc hb _ (inside_nn m) (inside_sum m))
    (bin_sum hd ht _ (fun _ => (Real.exp_pos _).le) (boundary_sum m))

end TwoD.B
