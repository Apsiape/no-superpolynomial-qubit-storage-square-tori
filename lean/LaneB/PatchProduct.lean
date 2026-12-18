import LaneB.BoundaryStep
import LaneB.Compare
import LaneB.Normalize
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem supported_inverse {D : Alg d} {s : Finset S} (hd : IsUnit D)
    (hs : Supported d s D) : Supported d s D⁻¹ := by
  refine support_iff_miss.mpr fun x hx a b => ?_
  have h := support_iff_miss.mp hs x hx a b
  show _ * _ = _ * _
  have he := congrArg (fun Z => D⁻¹ * Z * D⁻¹) h.eq
  simpa only [← mul_assoc,inv_l hd,one_mul,mul_assoc (D⁻¹ * _) D D⁻¹,inv_r hd,mul_one] using he.symm

theorem diff_similarity {D : Alg d} {s : Finset S} (hd : IsUnit D)
    (hs : Supported d sᶜ D) (X : Alg d) :
    boundaryDiff d s (similarity D X) = similarity D (boundaryDiff d s X) := by
  rw [diff_apply,similarity_apply,(avg_bimodule hs _).2,
    (avg_bimodule (supported_inverse hd hs) _).1,similarity_apply,diff_apply,mul_sub,sub_mul]

variable {τ : Type} [DecidableEq τ]

theorem marked_similarity {D : Alg d} {E : τ → Finset S} {I : Finset τ} (hd : IsUnit D)
    (hs : ∀ i ∈ I, Supported d (E i)ᶜ D) (X : Alg d) :
    marked d E I (similarity D X) = similarity D (marked d E I X) := by
  induction I using Finset.induction_on with
  | empty => rw [marked_empty,marked_empty]
  | @insert i I hi ih =>
    rw [marked_add _ hi,marked_add _ hi,ih (fun j hj => hs j (Finset.mem_insert_of_mem hj)),
      diff_similarity hd (hs _ (Finset.mem_insert_self _ _))]

theorem similarity_localized {D : Alg d} {s : Finset S} (hd : IsUnit D)
    (hs : Supported d s D) (X : Alg d) :
    ‖similarity D X‖ ≤ ‖X‖ + ‖D⁻¹‖*‖D‖*‖boundaryDiff d s X‖ := by
  have he := similarity_fixed hd ((supported_prod _ _ _ _ (avg_support s X) hs).2
    disjoint_compl_left)
  have hg : similarity D X = averageOut s X + similarity D (boundaryDiff d s X) := by
    rw [diff_apply,map_sub,he,add_sub_cancel]
  rw [hg]
  apply (norm_add_le _ _).trans
  refine add_le_add (avg_norm _ _) ?_
  rw [similarity_apply,mul_assoc _ ‖D‖,mul_comm ‖D‖,← mul_assoc ‖D⁻¹‖]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

theorem similarity_pair {A B : Op ι} (ha : IsUnit A) (hb : IsUnit B) (X : Op ι) :
    similarity (A*B) X = similarity B (similarity A X) := by
  have he : (A*B)⁻¹ = B⁻¹*A⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [mul_assoc,← mul_assoc A⁻¹,inv_l ha,one_mul,inv_l hb]
  simp only [similarity_apply,he,mul_assoc]

theorem patch_product {E : τ → Finset S} {D : τ → Alg d} {B a M : ℝ}
    (hb : 0 ≤ B) (ha : 0 ≤ a) (hm : 0 ≤ M)
    (l : List τ) (hl : l.Nodup) (hd : ∀ i ∈ l, IsUnit (D i))
    (hs : ∀ i ∈ l, Supported d (E i) (D i))
    (hp : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (E i) (E j))
    (hc : ∀ i ∈ l, ‖(D i)⁻¹‖*‖D i‖ ≤ B)
    (X : Alg d) (hx : ∀ I ⊆ l.toFinset, ‖marked d E I X‖ ≤ M*a^I.card) :
    ‖similarity (l.map D).prod X‖ ≤ M*(1+B*a)^l.length := by
  induction l generalizing X M with
  | nil =>
    have h := hx ∅ (Finset.empty_subset _)
    simpa [marked_empty,similarity_apply] using h
  | cons i l ih =>
    obtain ⟨hi,hl'⟩ := List.nodup_cons.mp hl
    have hdi := hd i List.mem_cons_self
    have hsi := hs i List.mem_cons_self
    have hin (j : τ) (hj : j ∈ l) : j ∈ i :: l := List.mem_cons_of_mem _ hj
    have hu : IsUnit (l.map D).prod := by
      apply List.prod_isUnit
      intro Z hZ
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hZ
      exact hd j (hin j hj)
    rw [List.map_cons,List.prod_cons,similarity_pair hdi hu,List.length_cons,pow_succ',← mul_assoc]
    refine ih (by positivity) hl' (fun j hj => hd j (hin j hj)) (fun j hj => hs j (hin j hj))
      (fun j hj k hk => hp j (hin j hj) k (hin k hk)) (fun j hj => hc j (hin j hj)) _ ?_
    intro I hI
    have hv : i ∉ I := fun h => hi (List.mem_toFinset.mp (hI h))
    have hI' : I ⊆ (i :: l).toFinset := by
      rw [List.toFinset_cons]
      exact Finset.Subset.trans hI (Finset.subset_insert _ _)
    have hIj : insert i I ⊆ (i :: l).toFinset := by
      rw [List.toFinset_cons]
      exact Finset.insert_subset_insert i hI
    have hsup (j : τ) (hj : j ∈ I) : Supported d (E j)ᶜ (D i) := by
      have g := hp i List.mem_cons_self j (hin _ (List.mem_toFinset.mp (hI hj)))
        (by rintro rfl; exact hv hj)
      exact supported_mono (fun _ h => Finset.mem_compl.mpr (Finset.disjoint_left.mp g h)) hsi
    rw [marked_similarity hdi hsup]
    apply (similarity_localized hdi hsi _).trans
    have ht := hx _ hIj
    rw [marked_add _ hv,Finset.card_insert_of_notMem hv,pow_succ] at ht
    apply (add_le_add (hx _ hI') (mul_le_mul (hc i List.mem_cons_self) ht
      (norm_nonneg _) hb)).trans
    exact le_of_eq (by ring)


end TwoD.B
