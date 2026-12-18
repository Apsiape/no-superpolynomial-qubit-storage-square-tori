import LaneB.SweepPrice
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


def swept (t : Finset S) (X : Alg d) :=
  siteSwap d t * liftR (Config d) X * siteSwap d t

theorem swept_empty (X : Alg d) : swept ∅ X = liftR (Config d) X := by
  rw [swept,exchange_empty,one_mul,mul_one]

theorem swept_hc (t : Finset S) {X : Alg d} (hx : HC X) : HC (swept t X) := by
  refine ⟨exchanged_herm t (lift_herm hx.1),?_⟩
  have h := unitary_similarity (exchange_unitary d t) (liftR (Config d) X)
  rw [similarity_apply,unitary_inv (exchange_unitary _ _),exchange_adj] at h
  rw [swept,h]
  exact (lift_norm X).trans hx.2

theorem swept_step {t : Finset S} {x : S} (hx : x ∉ t) (X : Alg d) :
    swept t X - swept (insert x t) X =
      siteSwap d t * (siteSwap d {x} * bracket (siteSwap d {x}) (liftR (Config d) X)) *
        siteSwap d t := by
  have h : siteSwap d (insert x t) = siteSwap d t * siteSwap d {x} := by
    rw [exchange_union d (by simpa : Disjoint t {x}),Finset.union_comm,Finset.singleton_union]
  have e : siteSwap d (insert x t) = siteSwap d {x} * siteSwap d t := by
    simpa only [conjTranspose_mul,exchange_adj] using congrArg Matrix.conjTranspose h
  unfold swept
  rw [congrArg (fun U => U * liftR (Config d) X) h,e,bracket,mul_sub,
    ← mul_assoc (siteSwap d {x}),exchange_sq,one_mul,mul_sub,sub_mul]
  simp only [mul_assoc]

def sweepFactor (b : Bounds) := (2:ℝ)^(1-alpha b) * ((b.d₀:ℝ)^4)^(alpha b)

theorem sweepFactor_nn (b : Bounds) : 0 ≤ sweepFactor b := by
  unfold sweepFactor; positivity

def stepCost (b : Bounds) (R s : ℕ) (g : ℝ) :=
  Real.exp (weightCost b * (perimeterRate b R * s)) * sweepFactor b * g^(alpha b / 2)

variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J β : ℝ} {h : Interaction e}

set_option maxHeartbeats 600000 in
theorem step_price {b : Bounds} (hh : Sheet d₀ r J z h) (hb : Bounded b β h)
    {x : Torus L} {s : ℕ} {t : Finset (Torus L)} (ht : Initial x s t) (hs : s ≤ L)
    {y : Torus L} (hy : y ∉ t) (F : Tests e) {X : Alg e} (hx : HC X) :
    let W := G β (energy h)
    rightNorm (W ⊗ₖ W) (swept t X - swept (insert y t) X) ≤
      stepCost b ⌈r⌉₊ s (grad F W X) := by
  let := config_ne e
  let W := G β (energy h)
  let U := siteSwap e {y}
  let Z := bracket U (liftR (Config e) X)
  have hu := unitary_bound (exchange_unitary e {y})
  have hn : ‖U*Z‖ ≤ 2 := by
    apply (norm_mul_le _ _).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) hu).trans
    apply (bracket_norm _ _).trans
    exact (mul_le_of_le_one_right (by positivity) ((lift_norm _).trans hx.2)).trans
      (mul_le_of_le_one_right (by norm_num) hu)
  have hr : rightNorm (W ⊗ₖ W) (U*Z) ≤ (b.d₀:ℝ)^4 * Real.sqrt (grad F W X) := by
    rw [rightNorm,mul_assoc,hs_unitary_left (⟨_,exchange_unitary e {y}⟩ : Matrix.unitaryGroup _ ℂ)]
    exact single_exchange_gradient hb F (hs_G (energy_hermitian h) β) X y
  dsimp only
  rw [swept_step hy]
  apply (sweep_weight hh hb ht hs (U*Z)).trans
  have hg := grad_nonneg F W X
  apply (mul_le_mul
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hn
        (sub_nonneg.mpr (alpha_lt b).le)) (Real.exp_pos _).le)
    (Real.rpow_le_rpow (hs_nn _) hr (alpha_pos b).le)
    (Real.rpow_nonneg (hs_nn _) _) (by positivity)).trans
  rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg _),Real.sqrt_eq_rpow,
    ← Real.rpow_mul hg,show (1/2:ℝ)*alpha b = alpha b/2 by ring]
  unfold stepCost sweepFactor W
  exact le_of_eq (by ring)

theorem sweep_steps {b : Bounds} (hh : Sheet d₀ r J z h) (hb : Bounded b β h)
    {x : Torus L} {s : ℕ} {t : Finset (Torus L)} (ht : Initial x s t) (hs : s ≤ L)
    (F : Tests e) {X : Alg e} (hx : HC X) :
    let W := G β (energy h)
    rightNorm (W ⊗ₖ W) (liftR (Config e) X - swept t X) ≤
      t.card * stepCost b ⌈r⌉₊ s (grad F W X) := by
  dsimp only
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with he|he
    · simp [he,swept_empty,rightNorm,TwoD.hs,hsSq]
    obtain ⟨y,hy,hm⟩ := t.exists_max_image (place x) he
    have hi : Initial x s (t.erase y) := by
      refine ⟨Finset.Subset.trans (Finset.erase_subset _ _) ht.1,?_⟩
      intro u hu v hv hlt
      have g := (Finset.mem_erase.mp hu).2
      refine Finset.mem_erase.mpr ⟨?_,ht.2 u g v hv hlt⟩
      intro e'
      subst v
      exact (hm _ g).not_gt hlt
    have h1 := ih (t.erase y) (Finset.erase_ssubset hy) hi
    have h2 := step_price hh hb hi hs (Finset.notMem_erase y t) F hx
    dsimp only at h2
    rw [Finset.insert_erase hy] at h2
    have hr (W A B C : Twin e) :
        rightNorm W (A-C) ≤ rightNorm W (A-B) + rightNorm W (B-C) := by
      rw [← sub_add_sub_cancel A B C,rightNorm,add_mul]
      exact hs_add _ _
    apply (hr _ _ (swept (t.erase y) X) _).trans
    apply (add_le_add h1 h2).trans
    rw [← add_one_mul,← Nat.cast_succ,Nat.succ_eq_add_one,Finset.card_erase_add_one hy]


end TwoD.B
