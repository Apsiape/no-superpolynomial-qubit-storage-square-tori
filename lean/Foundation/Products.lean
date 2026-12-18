import Foundation.Tests
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem G_scale (β : ℝ) (H : Op ι) : G 1 (β • H) = G β H := by
  simp only [G, partition, boltz, smul_smul, neg_mul, one_mul, one_div,
    inv_mul_eq_div]

def factorCost (b : Bounds) : ℝ :=
  (4:ℝ)^(1-alpha b) * ((b.d₀:ℝ)^2)^alpha b

theorem factorCost_nn (b : Bounds) : 0 ≤ factorCost b := by
  unfold factorCost
  positivity

theorem suffix_bound {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    (F : Tests d) (X : Alg d) (hx : HC X) (a c : Config d) (x : S)
    (s : Finset S) (hs : s.card ≤ b.m₀) :
    let W := G β (energy h)
    rightNorm W (bracket (mask {x} a c) X * mask s a c) ≤
      factorCost b * (grad F W X)^(alpha b / 2) := by
  let _ : Nonempty (Config d) := config_ne _
  let W := G β (energy h)
  let B := bracket (mask {x} a c) X
  have hk : (β • energy h).IsHermitian :=
    (energy_hermitian h).smul (show IsSelfAdjoint β by simp [IsSelfAdjoint])
  have he := short_kick hh hs (mask_local s a c) (le_of_eq (abs_of_pos (s₀_pos b)))
  have hD := mask_bound s a c
  have hu := strip_bound b _ _ B hk hD (he.trans (by linarith))
  rw [G_scale] at hu

  have hb : ‖B‖ ≤ 2 :=
    (bracket_norm _ X).trans ((mul_le_mul (mul_le_mul_of_nonneg_left
      (mask_bound {x} a c) (show (0:ℝ) ≤ 2 by norm_num)) hx.2 (norm_nonneg _)
        (by norm_num)).trans (by norm_num))
  have hg := grad_nonneg F W X
  have htest := single_gradient F W X x a c b.d₀ (hh.1 x).1
  apply hu.trans
  calc
    _ ≤ 4^(1-alpha b) * (((b.d₀:ℝ)^2 * Real.sqrt (grad F W X))^(alpha b)) := by
      apply mul_le_mul _ _ (Real.rpow_nonneg (hs_nn _) _) (by positivity)
      · exact Real.rpow_le_rpow (by positivity) (by linarith) (sub_nonneg.mpr (alpha_lt b).le)
      · exact Real.rpow_le_rpow (hs_nn _) htest (alpha_pos b).le
    _ = _ := by
      rw [Real.mul_rpow (sq_nonneg _) (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hg, show (1/2:ℝ)*alpha b = alpha b / 2 by ring, ← mul_assoc]
      rfl

theorem product_grad (W A B X : Op ι) (ha : ‖A‖ ≤ 1) :
    rightNorm W (bracket (A*B) X) ≤
    rightNorm W (bracket B X) + rightNorm W (bracket A X * B) := by
  have he : bracket (A*B) X * W = A * (bracket B X * W) + bracket A X * B * W := by
    simp only [bracket, mul_sub, sub_mul, mul_assoc]
    abel
  unfold rightNorm
  rw [he]
  apply (hs_add _ _).trans
  exact add_le_add_left ((hs_left _ _).trans
    (mul_le_of_le_one_left (hs_nn _) ha)) _

theorem mask_grad {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    (F : Tests d) (X : Alg d) (hx : HC X) (a c : Config d)
    (s : Finset S) (hs : s.card ≤ b.m₀) :
    let W := G β (energy h)
    rightNorm W (bracket (mask s a c) X) ≤
      s.card * (factorCost b * (grad F W X)^(alpha b / 2)) := by
  intro W
  induction s using Finset.induction_on with
  | empty =>
    simp [mask_empty, bracket, rightNorm, TwoD.hs, hsSq]
  | @insert x s hxs ih =>
    have ht : s.card ≤ b.m₀ := le_trans (Finset.card_le_card (Finset.subset_insert x s)) hs
    have hm : mask (insert x s) a c = mask {x} a c * mask s a c := by
      rw [mask_union (Finset.disjoint_singleton_left.mpr hxs), Finset.singleton_union]
    rw [hm, Finset.card_insert_of_notMem hxs, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (product_grad _ _ _ _ (mask_bound _ _ _)).trans
      (add_le_add (ih ht) (suffix_bound hh F X hx a c x s ht))

theorem piece_card {h : Interaction d} {β : ℝ} {b : Bounds} (hh : Bounded b β h)
    (s : Finset S) (hs : s.card ≤ b.m₀) : Fintype.card (Piece d s) ≤ (b.d₀+1)^b.m₀ := by
  calc
    _ = ∏ x : s, Fintype.card (Local d x.val) := Fintype.card_pi
    _ ≤ ∏ _ : s, (b.d₀+1) := by
      apply Finset.prod_le_prod
      intro x _
      change Fintype.card (Fin (d.dim x.val)) ≤ _
      rw [Fintype.card_fin]
      exact le_trans (hh.1 x.val).1 (Nat.le_succ _)
    _ = (b.d₀+1)^s.card := by simp
    _ ≤ _ := Nat.pow_le_pow_right (by omega) hs

theorem localizes_univ (X : Alg d) : Localizes Finset.univ X := by
  intro s hs a b
  have he : s = ∅ := Finset.eq_empty_of_forall_notMem fun x => Finset.disjoint_left.mp hs (Finset.mem_univ x)
  rw [he, mask_empty]
  exact Commute.one_right _

theorem sum_grad {τ : Type} (s : Finset τ) (W X : Op ι) (f : τ → Op ι) :
    rightNorm W (bracket (∑ i ∈ s, f i) X) ≤
    ∑ i ∈ s, rightNorm W (bracket (f i) X) := by
  simpa using right_sum s W X (fun _ => 1) f

def localCost (b : Bounds) : ℝ :=
  (((b.d₀+1)^b.m₀ : ℕ) : ℝ)^2 * b.J₀ * b.m₀ * factorCost b

theorem localCost_nn (b : Bounds) : 0 ≤ localCost b := by
  have := factorCost_nn b
  have hj := b.hJ
  unfold localCost
  have : 0 ≤ b.J₀ := by linarith
  positivity

theorem term_grad {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    (F : Tests d) (X : Alg d) (hx : HC X) (i : Fin h.count) :
    let W := G β (energy h)
    rightNorm W (bracket (β • h.term i) X) ≤ localCost b * (grad F W X)^(alpha b / 2) := by
  intro W
  let s := h.supp i
  obtain ⟨A,ha⟩ := h.localTerm i
  have hs : s.card ≤ b.m₀ := (hh.2 i).1
  have hc (u v : Piece d s) : ‖β • A u v‖ ≤ b.J₀ := by
    have he := entry_le (β • h.term i) (extendCfg s u) (extendCfg s v)
    have hh' := he.trans (hh.2 i).2
    rw [ha, Matrix.smul_apply, embed_entry] at hh'
    exact hh'
  have he : β • h.term i =
      ∑ u : Piece d s, ∑ v : Piece d s,
        (β • A u v) • mask s (extendCfg s u) (extendCfg s v) := by
    rw [ha, embed_expand]
    simp only [Finset.smul_sum, smul_assoc]
    rfl
  rw [he]
  let g := (grad F W X)^(alpha b / 2)
  have hg : 0 ≤ g := Real.rpow_nonneg (grad_nonneg _ _ _) _
  have hf := factorCost_nn b
  have hj : 0 < b.J₀ := lt_of_lt_of_le one_pos b.hJ
  calc
    _ ≤ ∑ _u : Piece d s, ∑ _v : Piece d s,
          b.J₀ * (s.card * (factorCost b * g)) := by
      apply (sum_grad _ _ _ _).trans
      apply Finset.sum_le_sum
      intro u _
      apply (right_sum _ _ _ _ _).trans
      apply Finset.sum_le_sum
      intro v _
      exact mul_le_mul (hc u v) (mask_grad hh F X hx _ _ s hs) (hs_nn _) hj.le
    _ = (Fintype.card (Piece d s) : ℝ)^2 * b.J₀ * s.card * factorCost b * g := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    _ ≤ _ := by
      unfold localCost
      have hc' := piece_card hh s hs
      dsimp only [g]
      have := grad_nonneg F W X
      gcongr

theorem comm_energy_bound {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    (F : Tests d) (X : Alg d) (hx : HC X) :
    let W := G β (energy h)
    rightNorm W (bracket (β • energy h) X) ≤
      (1 + b.I₀ * localCost b) * vol S * (grad F W X)^(alpha b / 2) := by
  intro W
  rw [bracket_sum h β _ X (localizes_univ X), rightNorm, Matrix.sum_mul]
  let g := (grad F W X)^(alpha b / 2)
  have hg : 0 ≤ g := Real.rpow_nonneg (grad_nonneg _ _ _) _
  have hc := localCost_nn b
  have ht : ((touching h Finset.univ).card : ℝ) ≤ vol S * b.I₀ := by
    unfold vol
    exact_mod_cast (touching_card hh Finset.univ).trans_eq (by rw [Finset.card_univ])
  apply (hs_sum _ _).trans
  calc
    _ ≤ ∑ _i ∈ touching h Finset.univ, localCost b * g :=
      Finset.sum_le_sum fun i _ => term_grad hh F X hx i
    _ ≤ (vol S * b.I₀) * (localCost b * g) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ht (mul_nonneg hc hg)
    _ = (b.I₀ * localCost b) * vol S * g := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hg
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact le_add_of_nonneg_left one_pos.le

/-- Lemma 4.1, display (1), including empty supports and all finite geometries. -/
theorem centrality (b : Bounds) (β : ℝ) (_hβ : 0 < β) : central b β := by
  have hc := localCost_nn b
  refine ⟨1 + b.I₀ * localCost b, by positivity, ?_⟩
  intro S _ _ d h hh F X hx
  exact (energy_control β (energy_hermitian h) hx.1).trans (comm_energy_bound hh F X hx)

end TwoD


