import Foundation.Taylor
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

/-- A tensor of local matrix units with identity elsewhere. Rows and
columns are full configurations. Only their restrictions to s matter. -/
def mask (s : Finset S) (a b : Config d) : Alg d :=
  Matrix.of fun i j => if (∀ x ∈ s, i x = a x ∧ j x = b x) ∧
    (∀ x ∉ s, i x = j x) then 1 else 0

def patch (s : Finset S) (a b : Config d) : Config d :=
  fun x => if x ∈ s then a x else b x

theorem mask_empty (a b : Config d) : mask ∅ a b = 1 := by
  ext i j
  simp [mask, Matrix.one_apply, funext_iff]

theorem mask_single (x : S) (a b : Config d) :
    mask {x} a b = site d x (Matrix.single (a x) (b x) 1) := by
  ext i j
  simp [mask, site, single_apply]
  split_ifs <;> simp_all

def matchOn (s : Finset S) (a b : Config d) := ∀ x ∈ s, a x = b x

theorem mask_row (s : Finset S) (a b i j : Config d) :
    mask s a b i j = if matchOn s i a ∧ j = patch s b i then 1 else 0 := by
  simp only [mask, of_apply]
  refine if_congr ⟨?_,?_⟩ rfl rfl
  · rintro ⟨h,g⟩
    refine ⟨fun x hx => (h x hx).1, ?_⟩
    funext x
    unfold patch
    split
    · exact (h _ ‹_›).2
    · exact (g _ ‹_›).symm
  · rintro ⟨h,rfl⟩
    exact ⟨fun x hx => ⟨h x hx, ite_eq_left hx⟩, fun x hx => (ite_eq_right hx).symm⟩

theorem mask_mul_apply (s : Finset S) (a b : Config d) (X : Alg d) (i j : Config d) :
    (mask s a b * X) i j = if matchOn s i a then X (patch s b i) j else 0 := by
  by_cases h : matchOn s i a <;> simp [Matrix.mul_apply, mask_row, h]

theorem mask_mul_disjoint {s t : Finset S} (h : Disjoint s t) (a b c e : Config d) :
    mask s a b * mask t c e = mask (s ∪ t) (patch s a c) (patch s b e) := by
  ext i j
  rw [mask_mul_apply, mask_row, mask_row]
  have hm : matchOn (s ∪ t) i (patch s a c) ↔
      matchOn s i a ∧ matchOn t (patch s b i) c := by
    constructor
    · intro hp
      constructor
      · intro x hx
        simpa [patch,hx] using hp x (Finset.mem_union_left _ hx)
      · intro x hx
        have hs : x ∉ s := Finset.disjoint_right.mp h hx
        simpa [patch,hs] using hp x (Finset.mem_union_right _ hx)
    · rintro ⟨hs,ht⟩ x hx
      by_cases hh : x ∈ s
      · simpa [patch,hh] using hs x hh
      · simpa [patch,hh] using ht x ((Finset.mem_union.mp hx).resolve_left hh)
  have he : patch t e (patch s b i) = patch (s ∪ t) (patch s b e) i := by
    funext x
    by_cases hx : x ∈ s
    · simp [patch,hx,Finset.disjoint_left.mp h hx]
    · simp [patch,hx]
  rw [he, hm]
  split_ifs <;> simp_all

theorem mask_congr (s : Finset S) {a b c e : Config d}
    (h : ∀ x ∈ s, a x = c x ∧ b x = e x) : mask s a b = mask s c e := by
  ext i j
  simp only [mask, of_apply]
  refine if_congr (and_congr_left' ⟨?_,?_⟩) rfl rfl
  · intro g x hx
    simpa only [← (h x hx).1, ← (h x hx).2] using g x hx
  · intro g x hx
    simpa only [(h x hx).1, (h x hx).2] using g x hx

theorem mask_commute {s t : Finset S} (h : Disjoint s t) (a b c e : Config d) :
    Commute (mask s a b) (mask t c e) := by
  show _ * _ = _ * _
  rw [mask_mul_disjoint h, mask_mul_disjoint h.symm, Finset.union_comm t]
  apply mask_congr
  intro x hx
  rcases Finset.mem_union.mp hx with hx|hx
  · simp [patch,hx,Finset.disjoint_left.mp h hx]
  · simp [patch,hx,Finset.disjoint_right.mp h hx]

theorem mask_union {s t : Finset S} (h : Disjoint s t) (a b : Config d) :
    mask s a b * mask t a b = mask (s ∪ t) a b := by
  rw [mask_mul_disjoint h]
  apply mask_congr
  intro x _
  simp [patch]

theorem mask_adjoint (s : Finset S) (a b : Config d) :
    (mask s a b)ᴴ = mask s b a := by
  ext i j
  simp only [conjTranspose_apply, mask, of_apply, apply_ite star, star_one, star_zero]
  refine if_congr (and_congr ?_ ?_) rfl rfl
  · simp only [and_comm]
  · exact ⟨fun h x hx => (h x hx).symm,fun h x hx => (h x hx).symm⟩

theorem mask_mul_same (s : Finset S) (a b c : Config d) :
    mask s a b * mask s b c = mask s a c := by
  ext i j
  have hb : matchOn s (patch s b i) b := fun x hx => ite_eq_left hx
  have he : patch s c (patch s b i) = patch s c i := by
    funext x
    by_cases hx : x ∈ s <;> simp [patch,hx]
  rw [mask_mul_apply, mask_row, mask_row, he]
  simp only [hb, true_and, ite_and]

theorem mask_bound (s : Finset S) (a b : Config d) : ‖mask s a b‖ ≤ 1 := by
  have h (x y : Config d) : ‖mask s x y‖ * ‖mask s x y‖ = ‖mask s y y‖ := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, mask_adjoint, mask_mul_same]
  nlinarith [h b b, h a b, sq_nonneg (‖mask s b b‖-1), sq_nonneg (‖mask s a b‖-1)]

def restrictCfg (s : Finset S) (a : Config d) : Piece d s := fun x => a x.val

def extendCfg (s : Finset S) (a : Piece d s) : Config d :=
  fun x => if hx : x ∈ s then a ⟨x,hx⟩ else ⟨0,d.pos x⟩

theorem restrict_extend (s : Finset S) (a : Piece d s) :
    restrictCfg s (extendCfg s a) = a := by
  funext x
  simp [restrictCfg, extendCfg, x.property]

theorem mask_piece (s : Finset S) (a b : Piece d s) (i j : Config d) :
    mask s (extendCfg s a) (extendCfg s b) i j =
    if a = restrictCfg s i then
      (if b = restrictCfg s j then (if ∀ x ∉ s, i x = j x then 1 else 0) else 0)
    else 0 := by
  have he : (∀ x ∈ s, i x = extendCfg s a x ∧ j x = extendCfg s b x) ↔
      a = restrictCfg s i ∧ b = restrictCfg s j := by
    constructor
    · intro h
      constructor <;> funext x
      · simpa [extendCfg, restrictCfg, x.property] using (h x x.property).1.symm
      · simpa [extendCfg, restrictCfg, x.property] using (h x x.property).2.symm
    · rintro ⟨rfl,rfl⟩ x hx
      simp [extendCfg, restrictCfg, hx]
  simp only [mask, of_apply, he, ite_and]

theorem embed_expand (s : Finset S) (A : Op (Piece d s)) :
    embed d s A = ∑ i, ∑ j, A i j • mask s (extendCfg s i) (extendCfg s j) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, mask_piece, smul_eq_mul,
    mul_ite, mul_zero, mul_one, embed, of_apply]
  rw [Finset.sum_eq_single (restrictCfg s i)]
  · simp only [ite_true, Finset.sum_ite_eq', Finset.mem_univ]
    rfl
  · intro b _ hb
    simp [hb]
  · simp

theorem embed_entry (s : Finset S) (A : Op (Piece d s)) (i j : Piece d s) :
    embed d s A (extendCfg s i) (extendCfg s j) = A i j := by
  have hh : ∀ x ∉ s, extendCfg s i x = extendCfg s j x := by
    intro x hx
    simp [extendCfg, hx]
  change (if ∀ x ∉ s, extendCfg s i x = extendCfg s j x then A (restrictCfg s (extendCfg s i)) (restrictCfg s (extendCfg s j)) else 0) = _
  rw [ite_eq_left hh, restrict_extend, restrict_extend]

def Localizes (s : Finset S) (A : Alg d) :=
  ∀ t : Finset S, Disjoint s t → ∀ a b : Config d, Commute A (mask t a b)

theorem mask_local (s : Finset S) (a b : Config d) : Localizes s (mask s a b) :=
  fun _ h _ _ => mask_commute h _ _ _ _

theorem local_commute {s t : Finset S} {A : Alg d} (h : Localizes s A)
    (ht : Disjoint s t) (B : Op (Piece d t)) : Commute A (embed d t B) := by
  rw [embed_expand]
  show _ * _ = _ * _
  simp only [Matrix.mul_sum, Matrix.sum_mul, mul_smul_comm, smul_mul_assoc, (h t ht _ _).eq]

theorem embed_local (s : Finset S) (A : Op (Piece d s)) : Localizes s (embed d s A) := by
  intro t h a b
  exact (local_commute (mask_local t a b) h.symm A).symm

theorem term_local (h : Interaction d) (i : Fin h.count) :
    Localizes (h.supp i) (h.term i) := by
  obtain ⟨A,ha⟩ := h.localTerm i
  rw [ha]
  exact embed_local _ _

theorem local_scale {s : Finset S} {A : Alg d} (h : Localizes s A)
    (c : ℝ) : Localizes s (c • A) := fun t ht x y => (h t ht x y).smul_left c

theorem local_bracket {s t : Finset S} {A B : Alg d} (h : Localizes s A)
    (g : Localizes t B) : Localizes (s ∪ t) (bracket A B) := by
  intro u hu x y
  obtain ⟨hs,ht⟩ := Finset.disjoint_union_left.mp hu
  have ha := h _ hs x y
  have hb := g _ ht x y
  exact (ha.mul_left hb).sub_left (hb.mul_left ha)

end TwoD

