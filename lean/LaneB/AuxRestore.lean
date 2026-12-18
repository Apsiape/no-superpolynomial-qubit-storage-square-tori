import LaneB.AuxSplit
import LaneB.Restore
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [Fintype τ] [DecidableEq τ]


def OuterRestore (w : S → ℝ) (L : Finset S) (D : Op (τ × Config d)) (C : ℝ) :=
  ∀ x ∈ L, ∀ X : Alg d, (∀ y ∈ L, w x < w y → Miss y X) →
    ‖auxRelative D X‖ ≤ C * w x * ‖X‖

theorem outer_restore_step {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) {D : Op (τ × Config d)}
    {L : Finset S} {C : ℝ} (hc : 0 ≤ C) (hr : OuterRestore w L D C)
    (E : Alg d) (s : Finset S) (hs : s ⊆ L) :
    ‖auxRelative D (averageOut (L \ s) E)‖ ≤
      ‖auxRelative D (averageOut L E)‖ + C * ∑ x ∈ s, w x * influence x E := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with he|he
    · simp [he]
    obtain ⟨x,hx,hm⟩ := s.exists_max_image w he
    have hx' := hs hx
    have ht := ih (s.erase x) (Finset.erase_ssubset hx) (Finset.Subset.trans (Finset.erase_subset _ _) hs)
    let T := L \ s
    have he' : L \ s.erase x = insert x T := by
      ext y
      by_cases h : y = x <;> simp [T,h,hx']
    have hn : x ∉ T := by simp [T,hx]
    rw [he',avg_insert hn,← avg_twirl] at ht
    have hh := hr x hx' (averageOut T (E-twirl x E)) (by
      intro y hy hxy
      exact avg_miss (Finset.mem_sdiff.mpr ⟨hy,fun h => not_le.mpr hxy (hm y h)⟩) _)
    have hi := hh.trans (mul_le_mul_of_nonneg_left
      ((avg_norm _ _).trans (twirl_dist x E)) (mul_nonneg hc (hw x)))
    rw [avg_sub,map_sub] at hi
    have hj := (norm_sub_le_norm_sub_add_norm_sub
      (auxRelative D (averageOut T E)) (auxRelative D (averageOut T (twirl x E))) 0)
    simp only [sub_zero] at hj
    apply (hj.trans (add_le_add hi ht)).trans_eq
    rw [← Finset.add_sum_erase _ _ hx]
    ring

theorem outer_restore_collar {w : S → ℝ} (hw : ∀ x, 0 ≤ w x) {D : Op (τ × Config d)} (hd : IsUnit D)
    {L : Finset S} {C : ℝ} (hc : 1 ≤ C) (hr : OuterRestore w L D C)
    (h : ∀ E : Alg d, Supported d Lᶜ E → Commute (external τ E) D) (E : Alg d) :
    ‖auxRelative D E‖ ≤ C * gauge w E := by
  have hc' := zero_le_one.trans hc
  have ht := outer_restore_step hw hc' hr E L (Finset.Subset.refl L)
  rw [Finset.sdiff_self,avg_empty,auxRelative_apply,auxRelative_apply,similarity_fixed hd (h _ (avg_support _ _))] at ht
  rw [gauge,mul_add]
  apply ht.trans
  exact add_le_add ((external_norm _).trans ((avg_norm _ _).trans (le_mul_of_one_le_left (norm_nonneg _) hc)))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ L) fun x _ _ => mul_nonneg (hw x) (influence_nn x E)) hc')




end TwoD.B
