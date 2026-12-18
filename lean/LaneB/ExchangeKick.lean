import LaneB.TwinRoot
import LaneB.Paths
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem kick_product (K X Y : Op ι) (t : ℝ) :
    kick K t (X*Y) = kick K t X * kick K t Y := by
  have e : boltz t K * boltz (-t) K = 1 := by
    rw [← boltz_add,add_neg_cancel]; simp [boltz,NormedSpace.exp_zero]
  simp only [kick,mul_assoc,← mul_assoc (boltz t K) (boltz (-t) K),e,one_mul]

theorem kick_id (K : Op ι) (t : ℝ) : kick K t 1 = 1 := by
  rw [kick,mul_one,← boltz_add,neg_add_cancel]
  simp [boltz,NormedSpace.exp_zero]

theorem sub_kronecker (A B : Op ι) (T : Op κ) : (A-B) ⊗ₖ T = A ⊗ₖ T - B ⊗ₖ T := by ext; simp [sub_mul]

theorem single_exchange_gradient {b : Bounds} {β : ℝ} {h : Interaction d}
    (hh : Bounded b β h) (F : Tests d) {W : Alg d} (hw : hs W = 1) (X : Alg d) (x : S) :
    rightNorm (W ⊗ₖ W) (bracket (siteSwap d {x}) (liftR (Config d) X)) ≤
      (b.d₀:ℝ)^4 * Real.sqrt (grad F W X) := by
  have he (a c : Local d x) : hs (((unitAt d x a c ⊗ₖ unitAt d x c a) *
      liftR (Config d) X - liftR (Config d) X * (unitAt d x a c ⊗ₖ unitAt d x c a)) *
      (W ⊗ₖ W)) ≤ (b.d₀:ℝ)^2 * Real.sqrt (grad F W X) := by
    rw [liftR,← mul_kronecker_mul,← mul_kronecker_mul,mul_one,one_mul,← sub_kronecker,
      ← mul_kronecker_mul,hs_tensor]
    apply le_trans (mul_le_of_le_one_right (hs_nn _) ((hs_left _ _).trans
      (by rw [hw,mul_one]; exact unit_norm _ _ _)))
    rw [unit_mask]
    exact single_gradient F W X x _ _ _ (hh.1 x).1
  simp only [rightNorm,bracket,exchange_single,Matrix.sum_mul,Matrix.mul_sum,
    ← Finset.sum_sub_distrib]
  apply (hs_sum _ _).trans
  apply le_trans (b := ∑ _ : Local d x, ∑ _ : Local d x, (b.d₀:ℝ)^2 * Real.sqrt (grad F W X))
  · exact Finset.sum_le_sum fun a _ => (hs_sum _ _).trans (Finset.sum_le_sum fun c _ => he a c)
  · simp only [Finset.sum_const,Finset.card_univ,Local,Fintype.card_fin,nsmul_eq_mul]
    have e : (d.dim x:ℝ) ≤ b.d₀ := Nat.cast_le.mpr (hh.1 x).1
    apply le_trans (b := (b.d₀:ℝ) * (b.d₀ * ((b.d₀:ℝ)^2 * Real.sqrt (grad F W X))))
    · gcongr
    · exact le_of_eq (by ring)

def swapCost (b : Bounds) : ℝ := 1 + 4*(b.d₀:ℝ)^2

theorem swapCost_ge (b : Bounds) : 1 ≤ swapCost b := by unfold swapCost; linarith [sq_nonneg (b.d₀:ℝ)]

theorem kick_one_exchange {b : Bounds} {β : ℝ} {h : Interaction d}
    (hh : Bounded b β h) {t : ℝ} (ht : |t| ≤ s₀ b) (x : S) :
    ‖kick (both (β • energy h)) t (siteSwap d {x})‖ ≤ swapCost b := by
  have hu (a c : Local d x) : ‖kick (β • energy h) t (unitAt d x a c)‖ ≤ 2 :=
    (short_supported b h β hh {x} (by simpa using b.hm) _ (unit_supported x a c) t ht).trans
      (mul_le_of_le_one_right (by norm_num) (unit_norm _ _ _))
  rw [exchange_single]
  simp only [kick,Matrix.mul_sum,Matrix.sum_mul]
  apply (norm_sum_le _ _).trans
  apply le_trans (b := ∑ _ : Local d x, ∑ _ : Local d x, (2:ℝ)*2)
  · refine Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    change ‖kick _ _ (_ ⊗ₖ _)‖ ≤ _
    rw [both_kick]
    exact (kron_bound _ _).trans (mul_le_mul (hu a c) (hu c a) (norm_nonneg _) (by norm_num))
  · simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Local,Fintype.card_fin]
    have e : (d.dim x:ℝ) ≤ b.d₀ := Nat.cast_le.mpr (hh.1 x).1
    apply le_trans (b := (b.d₀:ℝ)*(b.d₀*(2*2)))
    · gcongr
    · unfold swapCost; linarith

theorem kick_exchange {b : Bounds} {β : ℝ} {h : Interaction d}
    (hh : Bounded b β h) {t : ℝ} (ht : |t| ≤ s₀ b) (s : Finset S) :
    ‖kick (both (β • energy h)) t (siteSwap d s)‖ ≤ (swapCost b)^s.card := by
  induction s using Finset.induction_on with
  | empty =>
    rw [exchange_empty,kick_id,Finset.card_empty,pow_zero]
    exact unitary_bound (one_mem _)
  | @insert x s hx ih =>
    rw [Finset.card_insert_of_notMem hx,pow_succ',← Finset.singleton_union,
      ← exchange_union d (by simpa : Disjoint {x} s),kick_product]
    exact (norm_mul_le _ _).trans (mul_le_mul (kick_one_exchange hh ht x) ih
      (norm_nonneg _) (zero_le_one.trans (swapCost_ge b)))


end TwoD.B
