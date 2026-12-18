import LaneB.MixedStrip
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def weightCost (b : Bounds) := max (2 * s₀ b) 1

theorem weightCost_pos (b : Bounds) : 0 < weightCost b := one_pos.trans_le (le_max_right _ _)

theorem change_weight [Nonempty ι] (b : Bounds) {K D : Op ι} (hk : K.IsHermitian)
    (hd : D.IsHermitian) {v : ℝ} (hv : ‖K-D‖ ≤ v)
    (hc : ∀ t ∈ Set.Icc 0 (s₀ b), ‖kick K t (K-D)‖ ≤ 2*v) (X : Op ι) :
    rightNorm (G 1 D) X ≤ Real.exp (weightCost b*v) * ‖X‖^(1-alpha b) *
      (rightNorm (G 1 K) X)^(alpha b) := by
  have hn := (norm_nonneg _).trans hv
  refine weight_strip b hk hd X (Real.exp_pos _) ?_ ?_
  · apply (ratioFlow_bound (s₀_pos b).le hc).trans
    rw [Real.exp_le_exp,mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hn
  · apply (partition_ratio hk hd hv).trans
    rw [Real.exp_le_exp]
    exact le_mul_of_one_le_left hn (le_max_right _ _)

theorem kick_sum {τ : Type} (s : Finset τ) (K : Op ι) (V : τ → Op ι) (t : ℝ)
    (h : ∀ i ∈ s, ‖kick K t (V i)‖ ≤ 2 * ‖V i‖) :
    ‖kick K t (K-(K+∑ i ∈ s,V i))‖ ≤ 2 * ∑ i ∈ s, ‖V i‖ := by
  have e : K-(K+∑ i ∈ s,V i) = -(∑ i ∈ s,V i) := by abel
  rw [e,kick,mul_neg,neg_mul,norm_neg,Matrix.mul_sum,Matrix.sum_mul,Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum h)

theorem weights (b : Bounds) :
    ∃ C : ℝ, ∀ (S : Type) [Fintype S] [DecidableEq S] (e : Sites S) (h : Interaction e) β,
      Bounded b β h → ∀ (n : ℕ) (V : Fin n → Alg e),
      (∀ i, (V i).IsHermitian ∧ ∃ s : Finset S, s.card ≤ b.m₀ ∧ Supported e s (V i)) →
      ∀ X, rightNorm (G 1 (β • energy h + ∑ i, V i)) X ≤
        Real.exp (C*∑ i, ‖V i‖)*‖X‖^(1-alpha b)*(rightNorm (G β (energy h)) X)^(alpha b) := by
  refine ⟨weightCost b,?_⟩
  intro S _ _ e h β hh n V hv X
  let := config_ne e
  have hk := (energy_hermitian h).smul (show IsSelfAdjoint β by simp [IsSelfAdjoint])
  have hd : (∑ i, V i).IsHermitian := by
    rw [IsHermitian,conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => (hv i).1.eq
  rw [← G_scale β]
  refine change_weight b hk (hk.add hd) ?_ ?_ X
  · rw [show β • energy h - (β • energy h + ∑ i, V i) = -(∑ i, V i) by abel,norm_neg]
    exact norm_sum_le _ _
  · intro t ht
    refine kick_sum _ _ _ _ fun i _ => ?_
    obtain ⟨s,hs,hV⟩ := (hv i).2
    exact short_supported b h β hh s hs _ hV t (by rw [abs_of_nonneg ht.1]; exact ht.2)

end TwoD.B
