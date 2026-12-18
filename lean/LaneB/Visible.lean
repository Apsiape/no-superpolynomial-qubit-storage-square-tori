import LaneB.Decoupled
import LaneB.Register
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


def Visible (π : Alg d →L[ℂ] Op ι) :=
  π 1 = 1 ∧ (∀ A B, π (A*B) = π A * π B) ∧
  (∀ A, π Aᴴ = (π A)ᴴ) ∧ (∀ A, ‖π A‖ ≤ ‖A‖)

theorem visible_id (d : Sites S) : Visible (ContinuousLinearMap.id ℂ (Alg d)) :=
  ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ => le_rfl⟩

theorem visible_lift (d : Sites S) (κ : Type) [Fintype κ] [DecidableEq κ] :
    Visible (d := d) (liftC κ) :=
  ⟨lift_one,lift_mul,lift_adj,lift_norm⟩

theorem visible_unit {π : Alg d →L[ℂ] Op ι} (hπ : Visible π)
    {A : Alg d} (ha : A ∈ unitary (Alg d)) : π A ∈ unitary (Op ι) := by
  constructor
  · change (π A)ᴴ * π A = 1
    rw [← hπ.2.2.1,← hπ.2.1,show Aᴴ*A = 1 from ha.1,hπ.1]
  · change π A * (π A)ᴴ = 1
    rw [← hπ.2.2.1,← hπ.2.1,show A*Aᴴ = 1 from ha.2,hπ.1]

theorem embed_identity (d : Sites S) (s : Finset S) : embed d s 1 = 1 := by
  ext i j
  simp only [embed,of_apply,Matrix.one_apply]
  by_cases h : i = j
  · subst j; simp
  rw [ite_eq_right h]
  split
  · next e =>
    apply ite_eq_right
    intro g
    apply h
    funext x
    by_cases hx : x ∈ s
    · exact congrFun g ⟨x,hx⟩
    · exact e x hx
  · rfl

theorem embed_unitary (s : Finset S) {A : Op (Piece d s)}
    (ha : A ∈ unitary (Op (Piece d s))) : embed d s A ∈ unitary (Alg d) := by
  constructor
  · change (embed d s A)ᴴ * embed d s A = 1
    rw [embed_adj,← embed_mul,show Aᴴ*A = 1 from ha.1,embed_identity]
  · change embed d s A * (embed d s A)ᴴ = 1
    rw [embed_adj,← embed_mul,show A*Aᴴ = 1 from ha.2,embed_identity]

theorem embed_four (s : Finset S) (c : Fin 4 → ℂ) (u : Fin 4 → unitary (Op (Piece d s))) :
    embed d s (∑ i, c i • (u i : Op (Piece d s))) =
      ∑ i, c i • embed d s (u i : Op (Piece d s)) := by
  ext p q
  simp only [embed,of_apply,Matrix.sum_apply,Matrix.smul_apply]
  split <;> simp_all

theorem commute_region {π : Alg d →L[ℂ] Op ι} {Y : Op ι} {s : Finset S}
    (hm : ∀ U : Alg d, U ∈ unitary (Alg d) → Supported d s U → Commute (π U) Y)
    {X : Alg d} (hx : Supported d s X) : Commute (π X) Y := by
  obtain ⟨A,rfl⟩ := hx
  obtain ⟨u,c,e,_⟩ := CStarAlgebra.exists_sum_four_unitary A
  rw [e,embed_four,map_sum]
  show _ * _ = _ * _
  rw [Matrix.sum_mul,Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  exact ((hm _ (embed_unitary s (u i).property) ⟨_,rfl⟩).smul_left (c i)).eq

theorem commute_from_sites {π : Alg d →L[ℂ] Op ι} (hπ : Visible π) {Y : Op ι} {s : Finset S}
    (hm : ∀ x ∈ s, ∀ a b, Commute (π (unitAt d x a b)) Y)
    {X : Alg d} (hx : Supported d s X) : Commute (π X) Y := by
  have h (a b : Config d) (t : Finset S) (ht : t ⊆ s) : Commute (π (mask t a b)) Y := by
    induction t using Finset.induction_on with
    | empty => rw [mask_empty,hπ.1];exact Commute.one_left _
    | @insert x t hxt ih =>
      rw [← Finset.singleton_union,← mask_union (by simpa : Disjoint {x} t),
        mask_single,hπ.2.1]
      exact (hm x (ht (Finset.mem_insert_self _ _)) (a x) (b x)).mul_left
        (ih (Finset.Subset.trans (Finset.subset_insert _ _) ht))
  obtain ⟨A,rfl⟩ := hx
  rw [embed_expand]
  show _ * _ = _ * _
  simp only [map_sum,map_smul,Matrix.sum_mul,Matrix.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    ((h _ _ s (Finset.Subset.refl _)).smul_left _).eq


end TwoD.B
