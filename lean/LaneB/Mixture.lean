import LaneB.Control
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [Fintype τ] [DecidableEq τ]

theorem state_uniform {D : Op ι} (hd : 0 ≤ D) (hm : mass D = 1) (X : Op ι) :
    stateCost D X ≤ ‖X‖ := by
  have hn : hs (CFC.sqrt D) = 1 := by
    rw [hs,← mass_amp,sqrt_gram _ hd,hm,Real.sqrt_one]
  rw [state_root hd,rightNorm]
  exact (hs_left _ _).trans_eq (by rw [hn,mul_one])

theorem exceptional_cost {p e : τ → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (bad : Finset τ) {a δ : ℝ} (hb : ∑ i ∈ bad, p i ≤ δ)
    (he : ∀ i, 0 ≤ e i) (hg : ∀ i, i ∉ bad → e i ≤ a)
    (hf : ∀ i, i ∈ bad → e i ≤ 2) :
    ∑ i, p i * e i ^ 2 ≤ a^2 + 4*δ := by
  have h : ∀ i, p i * e i ^ 2 ≤ p i * a^2 + (if i ∈ bad then 4*p i else 0) := by
    intro i
    by_cases hi : i ∈ bad
    · rw [if_pos hi]
      apply le_add_of_nonneg_of_le (mul_nonneg (hp i) (sq_nonneg _))
      rw [mul_comm 4]
      exact mul_le_mul_of_nonneg_left (by nlinarith [he i,hf i hi]) (hp i)
    · rw [if_neg hi,add_zero]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (he i) (hg i hi) _) (hp i)
  apply (Finset.sum_le_sum fun i _ => h i).trans
  rw [Finset.sum_add_distrib,← Finset.sum_mul,hs,one_mul,← Finset.sum_filter,
    show Finset.univ.filter (fun i => i ∈ bad) = bad by ext; simp,← Finset.mul_sum]
  exact add_le_add le_rfl (by linarith)

theorem rms_triangle {p e f g : τ → ℝ} (hp : ∀ i, 0 ≤ p i) {b : ℝ}
    (he : ∑ i, p i * e i ^ 2 ≤ b^2) (hf : ∑ i, p i * f i ^ 2 ≤ b^2)
    (hg : ∀ i, 0 ≤ g i) (ht : ∀ i, g i ≤ e i + f i) :
    ∑ i, p i * g i^2 ≤ (2*b)^2 := by
  have h1 (i : τ) : p i*g i^2 ≤ 2*(p i*e i^2 + p i*f i^2) := by
    have h2 : g i^2 ≤ 2*(e i^2 + f i^2) := by
      nlinarith [pow_le_pow_left₀ (hg i) (ht i) 2,sq_nonneg (e i-f i)]
    exact (mul_le_mul_of_nonneg_left h2 (hp i)).trans_eq (by ring)
  apply (Finset.sum_le_sum fun i _ => h1 i).trans
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  linarith

theorem controlled_gap {D : Op (τ × ι)} (hd : 0 ≤ D) {W : τ → Op ι} (hw : ∀ i, 0 ≤ W i)
    {p : τ → ℝ} (hp : ∀ i, 0 ≤ p i) (h : ∀ i, subBlock D i i = p i • W i)
    {A B : τ → Op ι} {b : ℝ} (hb : 0 ≤ b)
    {e f : τ → ℝ} (he : ∑ i, p i * e i ^ 2 ≤ b^2) (hf : ∑ i, p i * f i ^ 2 ≤ b^2)
    (ht : ∀ i, gapCost (W i) (A i) (B i) ≤ e i + f i) :
    gapCost D (control A) (control B) ≤ 2*b := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [control_gap hd hw h]
  exact rms_triangle hp he hf (fun i => state_nn _ _) ht

theorem controlled_forcing {D : Op (τ × ι)} (hd : 0 ≤ D) {W : τ → Op ι} (hw : ∀ i, 0 ≤ W i)
    {p : τ → ℝ} (hp : ∀ i, 0 ≤ p i) (h : ∀ i, subBlock D i i = p i • W i)
    {A B : τ → Op ι} {b : ℝ} (hb : 0 ≤ b) {Ω : Op κ} (ho : 0 ≤ Ω)
    {X Y : τ → Op κ} {Z : Op κ} (hr : ∀ i, gapCost (W i) (A i) (B i) = gapCost Ω (X i) (Y i))
    (he : ∑ i, p i * gapCost Ω (X i) Z ^ 2 ≤ b^2)
    (hf : ∑ i, p i * gapCost Ω (Y i) Z ^ 2 ≤ b^2) :
    gapCost D (control A) (control B) ≤ 2*b := by
  apply controlled_gap hd hw hp h hb he hf
  intro i
  rw [hr,gap_flip Ω (Y i)]
  exact gap_triangle ho _ _ _


end TwoD.B
