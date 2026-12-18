import LaneB.Projected
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def paired (p r : S → ℕ) := fun x => max (p x) (r x)

theorem zone_paired (p r : S → ℕ) (m : ℕ) :
    zone (paired p r) m = zone p m ∩ zone r m := by
  ext x
  simp only [Finset.mem_inter,mem_zone,paired,max_le_iff]

theorem project_pair (p r : S → ℕ) (m : ℕ) (X : Alg d) :
    projectOnto d (zone (paired p r) m) X =
    projectOnto d (zone p m) (projectOnto d (zone r m) X) := by
  rw [zone_paired,project_inter]

theorem project_swap (s t : Finset S) (X : Alg d) :
    projectOnto d s (projectOnto d t X) = projectOnto d t (projectOnto d s X) :=
  avg_comm _ _ _

theorem layer_pair (p r : S → ℕ) (m : ℕ) (X : Alg d) :
    ‖layer d (paired p r) m X‖ ≤ ‖layer d p m X‖ + ‖layer d r m X‖ := by
  cases m with
  | zero =>
    rw [layer,project_pair,project_swap]
    exact (project_norm _ _).trans (le_add_of_nonneg_right (norm_nonneg _))
  | succ m =>
    have he : layer d (paired p r) (m+1) X =
        projectOnto d (zone r (m+1)) (layer d p (m+1) X) +
        projectOnto d (zone p m) (layer d r (m+1) X) := by
      simp only [layer,_root_.sub_apply,project_pair,map_sub]
      rw [project_swap (zone r (m+1)) (zone p (m+1)),project_swap (zone r (m+1)) (zone p m)]
      abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add (project_norm _ _) (project_norm _ _))

theorem weight_pair (p r : S → ℕ) (N : ℕ) (q : ℝ) (X : Alg d) :
    layerWeight (paired p r) N q X ≤ layerWeight p N q X + layerWeight r N q X := by
  unfold layerWeight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (layer_pair p r n X) (Real.exp_pos _).le

theorem beyond_zone (p : S → ℕ) (s n : ℕ) : zone (beyond p s) n = zone p (s+n) := by
  ext x
  rw [mem_zone,mem_zone,beyond]
  omega

theorem beyond_pair (p r : S → ℕ) (s : ℕ) :
    beyond (paired p r) s = paired (beyond p s) (beyond r s) := by
  funext x
  simp only [beyond,paired]
  omega

theorem support_path {p r : S → ℕ} {C D a b q : ℝ} {f : ℝ → Alg d}
    (hc : 0 ≤ C) (hd : 0 ≤ D) (hq : 1 ≤ q) (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (cuts : Finset ℝ)
    (h : ∀ t ∈ Set.Ioo a b, t ∉ cuts → ∃ H : Alg d,
      HasDerivAt f (bracket H (f t)) t ∧ Projected p H C D (q+8*C*(b-a)) ∧
        Projected r H C D (q+8*C*(b-a)))
    {s : ℕ} (hi : Supported d (zone (paired p r) s) (f a))
    (N : ℕ) (hp : ∀ x, beyond (paired p r) s x ≤ N) :
    layerWeight (beyond (paired p r) s) N q (f b) ≤
      2 * ‖f a‖ * Real.exp (layerCost s C D*(b-a)) := by
  rw [beyond_pair] at hp ⊢
  rw [zone_paired] at hi
  have h1 : Supported d (zone (beyond p s) 0) (f a) := by
    rw [beyond_zone,add_zero]
    exact supported_mono Finset.inter_subset_left hi
  have h2 : Supported d (zone (beyond r s) 0) (f a) := by
    rw [beyond_zone,add_zero]
    exact supported_mono Finset.inter_subset_right hi
  apply (weight_pair _ _ _ _ _).trans
  rw [two_mul,add_mul]
  apply add_le_add
  · rw [← layer_initial N (q+8*C*(b-a)) h1]
    apply projected_path hc hd hq hab hf cuts _ s N (fun x => (le_max_left _ _).trans (hp x))
    intro t ht hg
    obtain ⟨H,he,hh,_⟩ := h t ht hg
    exact ⟨H,he,hh⟩
  · rw [← layer_initial N (q+8*C*(b-a)) h2]
    apply projected_path hc hd hq hab hf cuts _ s N (fun x => (le_max_right _ _).trans (hp x))
    intro t ht hg
    obtain ⟨H,he,_,hh⟩ := h t ht hg
    exact ⟨H,he,hh⟩

end TwoD.B
