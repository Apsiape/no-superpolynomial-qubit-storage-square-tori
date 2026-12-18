import LaneB.CutTail
import LaneB.Bins
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {τ : Type} [Fintype τ]

theorem calc_sum {H : Op ι} (h : H.IsHermitian) (f : ℝ → ℂ) (V : τ → Op ι) :
    adCalc H f (∑ i, V i) = ∑ i, adCalc H f (V i) := by
  apply (rotate h.eigenvectorUnitary).injective
  change rotate h.eigenvectorUnitary _ = rotate h.eigenvectorUnitary _
  rw [map_sum]
  ext i j
  simp only [mode_calc h,map_sum,Matrix.sum_apply,Finset.mul_sum]

theorem cut_sum {H : Op ι} (h : H.IsHermitian) (V : τ → Op ι) {y : ℝ} (hy : |y| ≤ 1/2) :
    cutIntegral y H (∑ i, V i) = ∑ i, cutIntegral y H (V i) := by
  apply (rotate h.eigenvectorUnitary).injective
  change rotate h.eigenvectorUnitary _ = rotate h.eigenvectorUnitary _
  rw [map_sum]
  ext i j
  simp only [generator_entry h _ i j hy,map_sum,Matrix.sum_apply,Finset.mul_sum]

theorem bin_scaled {k : τ → ℕ} {f : τ → ℝ} {C : ℝ} (hb : BinBound k f C)
    {n : ℕ} (g : τ → Fin n → ℝ) {D : ℝ} (hd : 0 ≤ D)
    (hg : ∀ i, ∑ j, g i j ≤ D * f i) :
    BinBound (fun ij : τ × Fin n => k ij.1) (fun ij => g ij.1 ij.2) (D*C) := by
  intro m
  rw [Fintype.sum_prod_type]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hb m) hd)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : k i = m
  · simpa only [h,ite_true] using hg i
  · simp [h]

theorem weighted_bin {k : τ → ℕ} {f : τ → ℝ} {C : ℝ} (hb : BinBound k f C)
    {n a b : ℕ} (g : τ → Fin n → ℝ) {D R : ℝ} (hd : 0 ≤ D) (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i j, g i j ≤ D * f i * Real.exp (-(1+R*a)*j.val)) :
    BinBound (fun ij : τ × Fin n => k ij.1)
      (fun ij => Real.exp (R*↑(b+a*ij.2.val)) * g ij.1 ij.2) (2 * Real.exp (R*b) * D * C) := by
  apply bin_scaled hb (fun i j => Real.exp (R*↑(b+a*j.val)) * g i j) (by positivity)
  intro i
  have hi := hf i
  calc
    _ ≤ ∑ j : Fin n, Real.exp (-(1:ℝ)*j.val) * (Real.exp (R*b)*D*f i) := by
      apply Finset.sum_le_sum
      intro j _
      apply (mul_le_mul_of_nonneg_left (hg i j) (Real.exp_pos _).le).trans_eq
      rw [Nat.cast_add,Nat.cast_mul,mul_add,Real.exp_add,
        show -(1+R*a)*j.val = -1*(j.val:ℝ) + -(R*(a*(j.val:ℝ))) by ring,
        Real.exp_add,Real.exp_neg]
      field_simp
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      have he := exp_tail_sum (q := 1) le_rfl n
      rw [Finset.sum_range] at he
      apply (mul_le_mul_of_nonneg_right he
        (by positivity : 0 ≤ Real.exp (R*b)*D*f i)).trans_eq
      ring

end TwoD.B
