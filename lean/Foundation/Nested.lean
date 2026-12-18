import Foundation.Masks
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def touching (h : Interaction d) (s : Finset S) : Finset (Fin h.count) :=
  s.biUnion fun x => Finset.univ.filter fun i => x ∈ h.supp i

theorem touching_card {h : Interaction d} {β : ℝ} {b : Bounds} (hh : Bounded b β h)
    (s : Finset S) : (touching h s).card ≤ s.card * b.I₀ :=
  Finset.card_biUnion_le_card_mul _ _ _ fun x _ => (hh.1 x).2

theorem bracket_sum (h : Interaction d) (β : ℝ) (s : Finset S) (X : Alg d)
    (hx : Localizes s X) : bracket (β • energy h) X =
    ∑ i ∈ touching h s, bracket (β • h.term i) X := by
  have he : bracket (β • energy h) X = ∑ i, bracket (β • h.term i) X := by
    simp only [energy, Finset.smul_sum, bracket, Matrix.sum_mul, Matrix.mul_sum,
      Finset.sum_sub_distrib]
  rw [he]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  have dis : Disjoint s (h.supp i) := by
    apply Finset.disjoint_left.mpr
    intro x hxs hxi
    exact hi (Finset.mem_biUnion.mpr ⟨x,hxs,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hxi⟩⟩)
  obtain ⟨A,ha⟩ := h.localTerm i
  rw [ha, bracket, ((local_commute hx dis A).smul_right β).eq, sub_self]

theorem bracket_norm (X Y : Op ι) : ‖bracket X Y‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  exact (norm_sub_le _ _).trans ((add_le_add (norm_mul_le X Y) (norm_mul_le Y X)).trans
    (by apply le_of_eq; ring))

def adCost (b : Bounds) : ℝ := 2*b.m₀*b.I₀*b.J₀

theorem adCost_pos (b : Bounds) : 0 < adCost b := by
  have h : 0 < b.m₀ := b.hm
  have g : 0 < b.I₀ := b.hI
  have j : 0 < b.J₀ := lt_of_lt_of_le one_pos b.hJ
  unfold adCost
  positivity

theorem iterate_bound {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    (n k : ℕ) (s : Finset S) (hs : s.card ≤ (k+1)*b.m₀)
    (X : Alg d) (hx : Localizes s X) :
    (k.factorial : ℝ) * ‖(ad (β • energy h) ^ n) X‖ ≤
    adCost b ^ n * ((n+k).factorial : ℝ) * ‖X‖ := by
  induction n generalizing k s X with
  | zero => simp
  | succ n ih =>
    let F := ad (β • energy h) ^ n
    let Y := fun i => bracket (β • h.term i) X
    have hp := adCost_pos b
    have hj : 0 < b.J₀ := lt_of_lt_of_le one_pos b.hJ
    have hstep (i : Fin h.count) :
        ((k+1).factorial : ℝ) * ‖F (Y i)‖ ≤
        adCost b ^ n * ((n+(k+1)).factorial : ℝ) * (2*b.J₀*‖X‖) := by
      have hu : (h.supp i ∪ s).card ≤ (k+1+1)*b.m₀ := by
        apply (Finset.card_union_le _ _).trans
        rw [Nat.succ_mul (k+1)]
        exact (Nat.add_le_add (hh.2 i).1 hs).trans_eq (Nat.add_comm _ _)
      apply (ih (k+1) _ hu _ (local_bracket (local_scale (term_local h i) β) hx)).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply (bracket_norm _ _).trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hh.2 i).2 (by norm_num)) (norm_nonneg _)
    have hc : ((touching h s).card : ℝ) ≤ ((k:ℝ)+1)*b.m₀*b.I₀ := by
      exact_mod_cast (touching_card hh s).trans (Nat.mul_le_mul_right b.I₀ hs)
    rw [pow_succ, mul_apply_eq_comp, ad_apply, bracket_sum h β s X hx, map_sum]
    apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ) + 1 by positivity)
    rw [← mul_assoc, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, ← Nat.cast_mul,
      ← Nat.factorial_succ]
    calc
      _ ≤ ((k+1).factorial : ℝ) * ∑ i ∈ touching h s, ‖F (Y i)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ ∑ _i ∈ touching h s,
          adCost b ^ n * ((n+(k+1)).factorial : ℝ) * (2*b.J₀*‖X‖) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ => hstep i
      _ ≤ (((k:ℝ)+1)*b.m₀*b.I₀) *
          (adCost b ^ n * ((n+(k+1)).factorial : ℝ) * (2*b.J₀*‖X‖)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by
        rw [show n+1+k = n+(k+1) by omega, pow_succ]
        unfold adCost
        push_cast
        ring

theorem short_kick {b : Bounds} {β : ℝ} {h : Interaction d} (hh : Bounded b β h)
    {s : Finset S} (hs : s.card ≤ b.m₀) {X : Alg d} (hx : Localizes s X)
    {v : ℝ} (hv : |v| ≤ s₀ b) : ‖kick (β • energy h) v X‖ ≤ 2*‖X‖ := by
  have hp := adCost_pos b
  refine kick_bound_of_ad v (adCost b) _ _ ?_ hp.le ?_
  · apply (mul_le_mul_of_nonneg_right hv hp.le).trans
    rw [s₀, show (4:ℝ)*b.m₀*b.I₀*b.J₀ = 2*adCost b by unfold adCost; ring]
    apply le_of_eq
    field_simp
  · intro n
    simpa only [Nat.factorial_zero, Nat.cast_one, one_mul, Nat.add_zero] using
      iterate_bound hh n 0 s (by simpa using hs) X hx

theorem short_supported (b : Bounds) (h : Interaction d) (β : ℝ) (hh : Bounded b β h)
    (s : Finset S) (hs : s.card ≤ b.m₀) (X : Alg d) (hx : Supported d s X)
    (v : ℝ) (hv : |v| ≤ s₀ b) : ‖kick (β • energy h) v X‖ ≤ 2 * ‖X‖ := by
  obtain ⟨A,rfl⟩ := hx
  exact short_kick hh hs (embed_local _ _) hv

end TwoD
