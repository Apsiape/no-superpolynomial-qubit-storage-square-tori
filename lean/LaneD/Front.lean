import LaneD.PairTrack
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {b : Bounds} {β : ℝ} {h : Interaction d} {I : Finset (Fin h.count)}

open Real

def frontPrice (b : Bounds) (s : ℝ) (m k n : ℕ) :=
  exp (cutMass b m*s) * exp (perimeterRate b k * n*s) * exp (cutMass b m*s)

theorem frontPrice_pos (b : Bounds) (s : ℝ) (m k n : ℕ) : 0 < frontPrice b s m k n := by
  unfold frontPrice; positivity

theorem front_change [Nonempty ι] {H K : Op ι} {s M p : ℝ} {X : Op (ι × ι)}
    (hs : 0 ≤ s) (h1 : ∀ u ∈ Icc 0 s, ‖kick H u (H-K)‖ ≤ M)
    (h2 : ∀ u ∈ Icc 0 s, ‖kick K u (K-H)‖ ≤ M)
    (hx : ‖kick (combined K K) s X‖ ≤ p) :
    ‖kick (combined H K) s X‖ ≤ exp (M*s) * p * exp (M*s) := by
  rw [between_change (combined H K) (combined K K) (combined K K),combined_ratio,combined_ratio]
  exact three_cost ((lift_norm _).trans (ratioFlow_bound hs h1)) hx
    ((lift_norm _).trans (ratioFlow_bound hs h2))

theorem prune_bounded (hb : Bounded b β h) (a : Fin h.count → Bool) :
    Bounded b β (prune h a) :=
  varied_bound hb (w := fun i => factorAt (a i))
    (fun i => by cases a i <;> norm_num [factorAt])

variable {L : ℕ} {e : Sites (Torus L)} {d₀ Z : ℕ} {r J : ℝ} {g : Interaction e}
  {P : Finset (Torus L)} {a c : Fin g.count → Bool} {D : Finset (Fin g.count)}
  {x : Torus L} {n : ℕ} {s : ℝ}

theorem front_bound [Nonempty κ] (hh : Sheet d₀ r J Z g) (hb : Bounded b β g)
    (hc : CutSet g D a c) (hd : Divides (prune g a) P)
    (hn : n ≤ L) (hs : 0 ≤ s) (hs' : s ≤ s₀ b)
    {t : Finset (Torus L)} (ht : Initial x n t) :
    ‖kick (big κ (β • energy g) (cutBase β g a)) s (weave κ (siteSwap e (t ∩ P)))‖ ≤
      frontPrice b s D.card ⌈r⌉₊ n := by
  let _ := config_ne e
  have h0 := cut_corridor hb hc hs hs'
  have h1 := h0.there 0 ⟨le_rfl,zero_le_one⟩
  have h2 := h0.back 0 ⟨le_rfl,zero_le_one⟩
  simp only [zero_smul,add_zero] at h1 h2
  rw [weave_kick]
  exact front_change hs h1 h2 (sweep_kick hd (prune_sheet hh a) (prune_bounded hb a) ht hn hs hs')

theorem weave_step (κ : Type) [Fintype κ] [DecidableEq κ] (d : Sites S)
    {t : Finset S} {x : S} (hx : x ∉ t) :
    weave κ (siteSwap d (insert x t)) = weave κ (siteSwap d {x}) * weave κ (siteSwap d t) := by
  rw [weave,weave,weave,← lay_mul,exchange_union d (Finset.disjoint_singleton_left.mpr hx),
    Finset.singleton_union]

theorem err_unit_step {K X Y Q : Op ι} {z : ℂ} {M N q : ℝ} (hq : 0 < q)
    (hx : X ∈ unitary (Op ι)) (hy : ‖move K z Y‖ ≤ q)
    (h1 : Tested z (err K z Q X) M) (h2 : Tested z (err K z Q Y) N) :
    Tested z (err K z Q (X*Y)) (N+q*M) := by
  simpa only [one_mul] using tested_prod h1 h2 one_pos hq (unitary_bound hx) hy

theorem sweep_error {K Q : Op ((Config e × κ) × Config e)} {z : ℂ} {M p : ℝ}
    (hm : 0 ≤ M) (hp : 0 < p)
    (h1 : ∀ y, Tested z (err K z Q (weave κ (siteSwap e {y}))) M)
    (h2 : ∀ t, Initial x n t → ‖move K z (weave κ (siteSwap e (t ∩ P)))‖ ≤ p)
    {t : Finset (Torus L)} (ht : Initial x n t) :
    Tested z (err K z Q (weave κ (siteSwap e (t ∩ P)))) (t.card * (p*M)) := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    rcases t.eq_empty_or_nonempty with ht0|ht0
    · simp only [ht0,Finset.empty_inter,exchange_empty,weave,lay_one,err,move_one,
        one_mul,mul_one,sub_self,Finset.card_empty,Nat.cast_zero,zero_mul]
      exact tested_zero z
    obtain ⟨y,hy,hm'⟩ := t.exists_max_image (place x) ht0
    have hi : Initial x n (t.erase y) := by
      refine ⟨Finset.Subset.trans (Finset.erase_subset _ _) ht.1,?_⟩
      intro u hu v hv hlt
      have g' := (Finset.mem_erase.mp hu).2
      refine Finset.mem_erase.mpr ⟨?_,ht.2 u g' v hv hlt⟩
      intro e'
      subst v
      exact (hm' _ g').not_gt hlt
    have h3 := ih (t.erase y) (Finset.erase_ssubset hy) hi
    by_cases hP : y ∈ P
    · have he : t ∩ P = insert y (t.erase y ∩ P) := by
        ext i;by_cases h : i = y <;> simp [h,hy,hP]
      rw [he,weave_step κ e (fun h => Finset.notMem_erase y t (Finset.mem_inter.mp h).1)]
      apply tested_mono (err_unit_step hp (weave_unitary (exchange_unitary e {y}))
        (h2 _ hi) (h1 y) h3)
      rw [← add_one_mul,← Nat.cast_succ,Nat.succ_eq_add_one,Finset.card_erase_add_one hy]
    · have he : t ∩ P = t.erase y ∩ P := by ext i;by_cases h : i = y <;> simp [h,hP]
      rw [he]
      exact tested_mono h3 (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _))) (mul_nonneg hp.le hm))

theorem sweep_track [Nonempty κ] (hh : Sheet d₀ r J Z g) (hb : Bounded b β g)
    (hc : CutSet g D a c) (hd : Divides (prune g a) P)
    (hn : n ≤ L) (hs : 0 ≤ s) (hs' : s ≤ s₀ b) (hp : P ⊆ sq x n)
    {F : Tests e} {z : ℂ} {Q : Op (Config e × κ)} {M : ℝ}
    (hz : z.re = s) (hm : 0 ≤ M) (he : UniformTrack z β (energy g) Q F M) :
    let K := cutBase β g a
    let H := big κ (β • energy g) K
    let S := weave κ (siteSwap e P)
    let W := frontPrice b s D.card ⌈r⌉₊ n
    ‖kick H s S‖ ≤ W ∧ Tested z (err H z (Q ⊗ₖ powM (gibbs 1 K) z) S)
      ((sq x n).card * (W * ((b.d₀:ℝ)^4*M))) := by
  intro K H S W
  let _ := config_ne e
  have hk : K.IsHermitian := scaled_herm (energy_hermitian _) β
  have hH : H.IsHermitian := big_herm (scaled_herm (energy_hermitian _) β) hk
  have ht : Initial x n (sq x n) := ⟨Finset.Subset.refl _,fun _ _ _ hy _ => hy⟩
  have hv (t) (hi : Initial x n t) :
      ‖kick H s (weave κ (siteSwap e (t ∩ P)))‖ ≤ W := front_bound hh hb hc hd hn hs hs' hi
  have h1 := hv _ ht
  have h2 := sweep_error (mul_nonneg (pow_nonneg (Nat.cast_nonneg b.d₀) 4) hm)
    (show 0 < W from frontPrice_pos _ _ _ _ _) (single_swap hb hm he hk)
    (fun t hi => (move_cost hH hz _).le.trans (hv t hi)) ht
  rw [Finset.inter_eq_right.mpr hp] at h1 h2
  exact ⟨h1,h2⟩

end TwoD.D
