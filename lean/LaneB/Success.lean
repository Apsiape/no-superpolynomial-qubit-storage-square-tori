import LaneB.OrderBand
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [Fintype τ]

theorem protected_loss {T F X : Op ι} (ht : 0 ≤ T) {δ : ℝ} (hd : 0 ≤ δ)
    (hf : 0 ≤ F) (hf' : F ≤ δ • T) (he : X+F = T) : Close δ X T := by
  rw [Close,psd_iff,psd_iff,sub_smul,add_smul,one_smul]
  rw [eq_sub_iff_add_eq.mpr he]
  exact ⟨sub_le_sub_left hf' _,(sub_le_self _ hf).trans (le_add_of_nonneg_right
    (smul_nonneg hd ht))⟩

theorem early_lower {T A B F : Op ι} {p δ : ℝ}
    (hb : B ≤ p • T) (hf : F ≤ δ • T) (he : A+B+F = T) :
    (1-(p+δ)) • T ≤ A := by
  rw [sub_smul,add_smul,one_smul]
  apply sub_le_iff_le_add.mpr
  calc
    T = A + (B + F) := by rw [← add_assoc,he]
    _ ≤ _ := add_le_add le_rfl (add_le_add hb hf)

def lateError (a p δ R : ℝ) := a+p+δ+R*p

theorem successful_marginal {T A B F X Y : Op ι} {a p δ R : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hp : 0 ≤ p) (hd : 0 ≤ δ) (hr : 0 ≤ R)
    (ht : 0 ≤ T) (hb : 0 ≤ B) (hf : 0 ≤ F) (hy : 0 ≤ Y)
    (hb' : B ≤ p • T) (hf' : F ≤ δ • T) (he : A+B+F = T)
    (hx : Close a X A) (hy' : Y ≤ R • B) : Close (lateError a p δ R) (X+Y) T := by
  simp only [Close,psd_iff] at *
  have h1 := early_lower hb' hf' he
  have h2 : A ≤ T := by rw [← he]; exact (le_add_of_nonneg_right hb).trans (le_add_of_nonneg_right hf)
  constructor
  · have h3 := (smul_le_smul_of_nonneg_left h1 (sub_nonneg.mpr ha')).trans hx.1
    rw [smul_smul] at h3
    apply le_trans _ (h3.trans (le_add_of_nonneg_right hy))
    exact smul_le_smul_of_nonneg_right (by unfold lateError; nlinarith [mul_nonneg hr hp,mul_nonneg ha hd,mul_nonneg ha hp]) ht
  · have h3 := hx.2.trans (smul_le_smul_of_nonneg_left h2 (by linarith : 0 ≤ 1+a))
    have h4 := hy'.trans (smul_le_smul_of_nonneg_left hb' hr)
    rw [smul_smul] at h4
    apply (add_le_add h3 h4).trans
    rw [← add_smul]
    exact smul_le_smul_of_nonneg_right (by unfold lateError; linarith) ht

theorem matrix_failure (A : τ → Op ι) (T : Op ι) (s : τ → ℝ) {t r : ℝ} (ht : 0 ≤ t)
    (ha : ∀ i, 0 ≤ A i) (hs : ∀ i, r ≤ s i)
    (he : (∑ i, Real.exp (t*s i) • A i) ≤ T) : (∑ i, A i) ≤ Real.exp (-t*r) • T := by
  apply le_trans _ (smul_le_smul_of_nonneg_left he (Real.exp_pos _).le)
  rw [Finset.smul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [smul_smul,← Real.exp_add]
  exact le_smul_of_one_le_left (ha i) (Real.one_le_exp_iff.mpr
    (by nlinarith [mul_le_mul_of_nonneg_left (hs i) ht]))

theorem order_sum {A B : τ → Op ι} {l u : ℝ}
    (h : ∀ i, OrderBand l u (A i) (B i)) : OrderBand l u (∑ i, A i) (∑ i, B i) := by
  rw [OrderBand,Finset.smul_sum,Finset.smul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (h i).1,Finset.sum_le_sum fun i _ => (h i).2⟩

theorem order_rescale {A B : Op ι} {l u t : ℝ} (ht : 0 ≤ t) (h : OrderBand l u A B) :
    OrderBand l u (t • A) (t • B) :=
  band_map (fun X => t • X) (fun _ _ he => smul_le_smul_of_nonneg_left he ht)
    (fun _ _ => smul_comm _ _ _) h


end TwoD.B
