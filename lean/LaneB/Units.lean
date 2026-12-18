import LaneB.Kadison
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem mul_mask_apply (s : Finset S) (a b : Config d) (X : Alg d) (i j : Config d) :
    (X * mask s a b) i j = if matchOn s j b then X i (patch s a j) else 0 := by
  have h := congrArg star (mask_mul_apply s b a Xᴴ j i)
  rw [← conjTranspose_apply, conjTranspose_mul, mask_adjoint, conjTranspose_conjTranspose] at h
  simpa [apply_ite] using h

theorem mask_support {s : Finset S} {X : Alg d}
    (h : ∀ a b : Config d, Commute X (mask sᶜ a b)) : Supported d s X := by
  refine ⟨Matrix.of fun a b => X (extendCfg s a) (extendCfg s b), ?_⟩
  ext i j
  let v : Config d := fun x => ⟨0, d.pos x⟩
  let k := extendCfg s (restrictCfg s j)
  have hk : matchOn sᶜ k v := by
    intro x hx
    simp [k, extendCfg, Finset.mem_compl.mp hx, v]
  have hi : matchOn sᶜ i i := fun _ _ => rfl
  have he := congrArg (fun Y : Alg d => Y i k) (h i v).eq
  change (X * mask sᶜ i v) i k = (mask sᶜ i v * X) i k at he
  rw [mul_mask_apply, mask_mul_apply, ite_eq_left hk, ite_eq_left hi] at he
  have hp : patch sᶜ v i = extendCfg s (restrictCfg s i) := by
    funext x
    by_cases h : x ∈ s <;> simp [patch, h, extendCfg, restrictCfg, v]
  have hp' : patch sᶜ i k = patch s j i := by
    funext x
    by_cases h : x ∈ s <;> simp [patch, h, k, extendCfg, restrictCfg]
  rw [hp,hp'] at he
  rw [embed_out]
  split
  · next g =>
    have ht : patch s j i = j := by
      funext x
      by_cases hx : x ∈ s <;> simp [patch, hx, g x]
    rw [ht] at he
    exact he
  · next g =>
    have hj : ¬matchOn sᶜ j i := fun q => g fun x hx => (q x (Finset.mem_compl.mpr hx)).symm
    have hf := congrArg (fun Y : Alg d => Y i j) (h i i).eq
    change (X * mask sᶜ i i) i j = (mask sᶜ i i * X) i j at hf
    rw [mul_mask_apply, mask_mul_apply, ite_eq_right hj, ite_eq_left hi,
      show patch sᶜ i i = i by funext x; simp [patch]] at hf
    exact hf.symm

def fill (d : Sites S) (x : S) (a : Local d x) : Config d :=
  Function.update (fun y => (⟨0, d.pos y⟩ : Local d y)) x a

def unitAt (d : Sites S) (x : S) (a b : Local d x) : Alg d :=
  site d x (Matrix.single a b 1)

theorem unit_mask (x : S) (a b : Local d x) :
    unitAt d x a b = mask {x} (fill d x a) (fill d x b) := by
  simp [mask_single,unitAt,fill]

theorem unit_adj (x : S) (a b : Local d x) : (unitAt d x a b)ᴴ = unitAt d x b a := by
  rw [unit_mask,mask_adjoint,unit_mask]

theorem unit_norm (x : S) (a b : Local d x) : ‖unitAt d x a b‖ ≤ 1 := by
  rw [unit_mask]; exact mask_bound _ _ _

theorem unit_mul (x : S) (a b c f : Local d x) :
    unitAt d x a b * unitAt d x c f = if b = c then unitAt d x a f else 0 := by
  by_cases e : b = c
  · subst c
    simp only [unit_mask,mask_mul_same,ite_true]
  · rw [ite_eq_right e]
    ext i j
    rw [unit_mask, unit_mask, mask_mul_apply, mask_row, Matrix.zero_apply]
    have h : ¬matchOn {x} (patch {x} (fill d x b) i) (fill d x c) := by
      intro q
      exact e (by simpa [patch,fill] using q x (Finset.mem_singleton_self _))
    simp [h]

theorem unit_sum (d : Sites S) (x : S) : ∑ a, unitAt d x a a = 1 := by
  ext i j
  simp only [Matrix.sum_apply, unitAt, site, of_apply, single_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    simp
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun a _ => ?_
    split
    · next h =>
      rw [ite_eq_right]
      exact fun he => hij (funext fun y => by
        by_cases hy : y = x
        · subst y; exact he.1.symm.trans he.2
        · exact h y hy)
    · rfl

theorem unit_comm {x y : S} (h : x ≠ y) (a b : Local d x) (c f : Local d y) :
    Commute (unitAt d x a b) (unitAt d y c f) := by
  rw [unit_mask,unit_mask]
  exact mask_commute (by simpa using h) _ _ _ _

def Miss (x : S) (X : Alg d) := ∀ a b, Commute X (unitAt d x a b)

theorem support_iff_miss {s : Finset S} {X : Alg d} :
    Supported d s X ↔ ∀ x ∉ s, Miss x X := by
  constructor
  · rintro ⟨A,rfl⟩ x hx a b
    rw [unit_mask]
    exact embed_local _ _ _ (by simpa using hx) _ _
  · intro h
    apply mask_support
    intro a b
    suffices ∀ t, Disjoint t s → Commute X (mask t a b) from this _ disjoint_compl_left
    intro t
    induction t using Finset.induction_on with
    | empty => simp [mask_empty]
    | @insert x t hx ih =>
      intro ht
      rw [Finset.disjoint_insert_left] at ht
      rw [← Finset.singleton_union, ← mask_union (by simpa using hx : Disjoint {x} t), mask_single]
      exact (h x ht.1 _ _).mul_right (ih ht.2)

end TwoD.B
