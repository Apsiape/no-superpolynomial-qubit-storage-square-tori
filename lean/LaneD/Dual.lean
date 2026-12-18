import LaneD.Short
import LaneD.Path
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 100000

open TwoD.A TwoD.B

/-- Dual tests on the short strip. Only the endpoint inequalities are
needed, even when a test is multiplied by two arbitrary contractions. -/
structure DualTest (f : ℂ → Op ι) : Prop where
  slab : OnStrip 0 (1/2) f
  left : ∀ z : ℂ, z.re = 0 → ∀ X, ‖trace (f z * X)‖ ≤ ‖X‖
  mid : ∀ z : ℂ, z.re = 1/2 → hs (f z) ≤ 1

def Tested (z : ℂ) (X : Op ι) (B : ℝ) : Prop :=
  ∀ f : ℂ → Op ι, DualTest f → ‖trace (f z * X)‖ ≤ B

variable {f : ℂ → Op ι} {A X Y : Op ι} {z : ℂ} {B C : ℝ}

theorem dual_mul_right (h : DualTest f) (ha : ‖A‖ ≤ 1) :
    DualTest (fun z => f z * A) := by
  refine ⟨slab_mul h.slab (slab_const _),?_,?_⟩
  · intro z hz X
    rw [mul_assoc]
    exact (h.left z hz _).trans ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ha))
  · intro z hz
    exact (hs_right _ _).trans ((mul_le_of_le_one_right (hs_nn _) ha).trans (h.mid z hz))

theorem dual_mul_left (h : DualTest f) (ha : ‖A‖ ≤ 1) :
    DualTest (fun z => A * f z) := by
  refine ⟨slab_mul (slab_const _) h.slab,?_,?_⟩
  · intro z hz X
    rw [mul_assoc,trace_mul_comm A,mul_assoc]
    exact (h.left z hz _).trans ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ha))
  · intro z hz
    exact (hs_left _ _).trans ((mul_le_of_le_one_left (hs_nn _) ha).trans (h.mid z hz))

theorem test_cs (A X : Op ι) : ‖trace (A*X)‖ ≤ hs A * hs X := by
  simpa only [conjTranspose_conjTranspose,hs_adj] using trace_cs Aᴴ X

theorem dual_mid (h : DualTest f) (hz : z.re = 1/2) (X : Op ι) :
    ‖trace (f z * X)‖ ≤ hs X :=
  (test_cs _ _).trans (mul_le_of_le_one_left (hs_nn _) (h.mid z hz))

theorem dual_bound (h : DualTest f) (hz : z.re ∈ Icc (0:ℝ) (1/2)) (X : Op ι) :
    ‖trace (f z * X)‖ ≤ (1 + ‖vecHS (ι := ι)‖) * ‖X‖ := by
  let C := 1 + ‖vecHS (ι := ι)‖
  by_cases he : X = 0
  · simp [he]
  have hc : 0 < C * ‖X‖ := mul_pos (by unfold C; positivity) (norm_pos_iff.mpr he)
  have h1 : ‖X‖ ≤ C * ‖X‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg _))
  have h2 : hs X ≤ C * ‖X‖ := by
    rw [← vecHS_norm]
    exact (vecHS.le_opNorm X).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg _))
  have hb := slab_three (slab_trace (slab_mul h.slab (slab_const X))) (by norm_num)
    (fun z hz => (h.left z hz X).trans h1) (fun z hz => (dual_mid h hz X).trans h2) (z := z) hz
  rw [← Real.rpow_add hc,sub_add_cancel,Real.rpow_one] at hb
  exact hb

theorem tested_zero (z : ℂ) : Tested z (0 : Op ι) 0 := by
  intro f _
  simp

theorem tested_mono (h : Tested z X B) (he : B ≤ C) : Tested z X C :=
  fun f hf => (h f hf).trans he

theorem tested_add (h : Tested z X B) (k : Tested z Y C) : Tested z (X+Y) (B+C) := by
  intro f hf
  rw [mul_add,trace_add]
  exact (norm_add_le _ _).trans (add_le_add (h f hf) (k f hf))

theorem tested_sub (h : Tested z X B) (k : Tested z Y C) : Tested z (X-Y) (B+C) := by
  intro f hf
  rw [mul_sub,trace_sub]
  exact (norm_sub_le _ _).trans (add_le_add (h f hf) (k f hf))

theorem tested_smul (h : Tested z X B) (a : ℂ) : Tested z (a • X) (‖a‖ * B) := by
  intro f hf
  rw [mul_smul_comm,trace_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (h f hf) (norm_nonneg _)

theorem tested_sum {α : Type} (s : Finset α) (X : α → Op ι) (b : α → ℝ)
    (h : ∀ i ∈ s, Tested z (X i) (b i)) : Tested z (∑ i ∈ s, X i) (∑ i ∈ s, b i) := by
  intro f hf
  rw [Matrix.mul_sum,trace_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => h i hi f hf)

theorem tested_left_unit (h : Tested z X B) (ha : ‖A‖ ≤ 1) : Tested z (A*X) B := by
  intro f hf
  rw [← mul_assoc]
  exact h (fun w => f w * A) (dual_mul_right hf ha)

theorem tested_right_unit (h : Tested z X B) (ha : ‖A‖ ≤ 1) : Tested z (X*A) B := by
  intro f hf
  rw [← mul_assoc,trace_mul_cycle]
  exact h (fun w => A * f w) (dual_mul_left hf ha)

theorem normalize_op {A : Op ι} {p : ℝ} (hp : 0 < p) (ha : ‖A‖ ≤ p) :
    ‖(p:ℂ)⁻¹ • A‖ ≤ 1 := by
  rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,
    inv_mul_le_iff₀ hp,mul_one]
  exact ha

theorem tested_left (h : Tested z X B) {p : ℝ} (hp : 0 < p) (ha : ‖A‖ ≤ p) :
    Tested z (A*X) (p*B) := by
  have he := tested_smul (tested_left_unit h (normalize_op hp ha)) (p:ℂ)
  rwa [smul_mul_assoc,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne'),
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at he

theorem tested_right (h : Tested z X B) {p : ℝ} (hp : 0 < p) (ha : ‖A‖ ≤ p) :
    Tested z (X*A) (p*B) := by
  have he := tested_smul (tested_right_unit h (normalize_op hp ha)) (p:ℂ)
  rwa [mul_smul_comm,smul_inv_smul₀ (Complex.ofReal_ne_zero.mpr hp.ne'),
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at he

theorem tested_prod {K Q : Op ι} (hX : Tested z (err K z Q X) B)
    (hY : Tested z (err K z Q Y) C) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hx : ‖X‖ ≤ p) (hy : ‖move K z Y‖ ≤ q) :
    Tested z (err K z Q (X*Y)) (p*C + q*B) := by
  rw [err_product]
  exact tested_add (tested_left hY hp hx) (tested_right hX hq hy)

end TwoD.D
