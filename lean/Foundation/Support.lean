import Foundation.Partial
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem embed_out (s : Finset S) (A : Op (Piece d s)) (i j : Config d) :
    embed d s A i j = if ∀ x ∉ s, i x = j x then
      A (restrictCfg s i) (restrictCfg s j) else 0 := rfl

theorem embed_mul (s : Finset S) (A B : Op (Piece d s)) :
    embed d s (A * B) = embed d s A * embed d s B := by
  ext i j
  have hm (a : Piece d s) : matchOn s i (extendCfg s a) ↔ restrictCfg s i = a := by
    constructor
    · intro h
      funext x
      simpa [extendCfg, restrictCfg, x.property] using h x x.property
    · rintro rfl x hx
      simp [extendCfg, restrictCfg, hx]
  have he (b : Piece d s) :
      restrictCfg s (patch s (extendCfg s b) i) = b := by
    funext x
    simp [restrictCfg, patch, extendCfg, x.property]
  have hp (b : Piece d s) : (∀ x ∉ s, patch s (extendCfg s b) i x = j x) ↔
      ∀ x ∉ s, i x = j x := by
    constructor <;> intro h x hx <;> simpa [patch,hx] using h x hx
  rw [embed_expand s A, embed_out]
  simp only [Matrix.sum_mul, smul_mul_assoc, Matrix.sum_apply, Matrix.smul_apply,
    mask_mul_apply, hm, embed_out, he, hp, smul_eq_mul]
  rw [Finset.sum_eq_single (restrictCfg s i)]
  · split <;> simp_all [Matrix.mul_apply]
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

theorem embed_adj (s : Finset S) (A : Op (Piece d s)) :
    (embed d s A)ᴴ = embed d s Aᴴ := by
  ext i j
  have he : (∀ x ∉ s, j x = i x) ↔ ∀ x ∉ s, i x = j x :=
    ⟨fun h x hx => (h x hx).symm, fun h x hx => (h x hx).symm⟩
  simp only [conjTranspose_apply, embed_out, he]
  split <;> simp

theorem supported_mono {s t : Finset S} (h : s ⊆ t) {X : Alg d}
    (hx : Supported d s X) : Supported d t X := by
  obtain ⟨A,rfl⟩ := hx
  refine ⟨Matrix.of fun a b => embed d s A (extendCfg t a) (extendCfg t b), ?_⟩
  ext i j
  have he (k : Config d) : restrictCfg s (extendCfg t (restrictCfg t k)) = restrictCfg s k := by
    funext x
    simp [restrictCfg, extendCfg, h x.property]
  rw [embed_out, embed_out]
  split
  · next ho =>
      have ht (x : S) (hx : x ∉ t) := ho x (fun g => hx (h g))
      rw [ite_eq_left ht, of_apply, embed_out, he, he]
      rw [ite_eq_left]
      intro x hn
      by_cases hx : x ∈ t
      · simpa [extendCfg, hx, restrictCfg] using ho x hn
      · simp [extendCfg, hx]
  · next ho =>
      split
      · next ht =>
          rw [of_apply, embed_out, ite_eq_right]
          intro heq
          apply ho
          intro x hn
          by_cases hx : x ∈ t
          · simpa [extendCfg, hx, restrictCfg] using heq x hn
          · exact ht x hx
      · rfl

theorem supported_prod (s t : Finset S) (A B : Alg d)
    (ha : Supported d s A) (hb : Supported d t B) :
    Supported d (s ∪ t) (A*B) ∧ (Disjoint s t → Commute A B) := by
  constructor
  · obtain ⟨C,hc⟩ := supported_mono (Finset.subset_union_left (s₂ := t)) ha
    obtain ⟨D,hd⟩ := supported_mono (Finset.subset_union_right (s₁ := s)) hb
    exact ⟨C*D, by rw [hc, hd, embed_mul]⟩
  · obtain ⟨C,rfl⟩ := ha
    obtain ⟨D,rfl⟩ := hb
    exact fun h => local_commute (embed_local s C) h D

end TwoD
