import LaneB.RowLocalBlock
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


open TwoD.J
variable {I : Type} {w : I → Finset S} {is : List I} {r ε η : ℝ}
  {u v : Finset S} {D U V A B : I → Alg d}

theorem pay_sites (hs : is.Pairwise fun i j => Disjoint (w i) (w j))
    (hw : ∀ i ∈ is, Supported d (w i) (U i))
    (hd : ∀ i ∈ is, Supported d (w i) (D i)) (j : ℕ) :
    Supported d (footprint w is) (pay D U is j) := by
  induction is generalizing j with
  | nil => exact sup_one _ _
  | cons x xs ih =>
    obtain ⟨_,hs⟩ := List.pairwise_cons.mp hs
    have hw' : ∀ i ∈ xs, Supported d (w i) (U i) := fun i hi => hw i (by simp [hi])
    cases j with
    | zero =>
      rw [pay_head]
      exact (supported_prod _ _ _ _ (hd x (by simp)) (word_support xs hw')).1
    | succ j =>
      rw [pay_next]
      exact (supported_prod _ _ _ _ (hw x (by simp))
        (ih hs hw' (fun i hi => hd i (by simp [hi])) j)).1

theorem pay_loss (hs : is.Pairwise fun i j => Disjoint (w i) (w j))
    (hw : ∀ i ∈ is, Supported d (w i) (U i))
    (hd : ∀ i ∈ is, Supported d (w i) (D i)) (j : ℕ)
    (hl : ∀ i, is[j]? = some i → keep d v (D i) = keep d v (U i)) :
    keep d v (pay D U is j) = keep d v (is.map U).prod := by
  induction is generalizing j with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,hs⟩ := List.pairwise_cons.mp hs
    have hw' : ∀ i ∈ xs, Supported d (w i) (U i) := fun i hi => hw i (by simp [hi])
    have hd' : ∀ i ∈ xs, Supported d (w i) (D i) := fun i hi => hd i (by simp [hi])
    rw [List.map_cons,List.prod_cons,
      keep_product _ (footprint_sep hx) (hw x (by simp)) (word_support xs hw')]
    cases j with
    | zero =>
      rw [pay_head,keep_product _ (footprint_sep hx) (hd x (by simp)) (word_support xs hw'),
        hl x (by simp)]
    | succ j =>
      rw [pay_next,keep_product _ (footprint_sep hx) (hw x (by simp)) (pay_sites hs hw' hd' j),
        ih hs hw' hd' j (by simpa using hl)]

theorem local_support (hs : is.Pairwise fun i j => Disjoint (w i) (w j))
    (h : ∀ i ∈ is, PatchPair (w i) v u ε η (D i) (U i) (V i) (A i) (B i))
    (he : 0 ≤ ε) (hr : 0 ≤ η) (hsr : price is.length*η ≤ 1) (hse : price is.length*ε ≤ 1)
    (i j : Fin (is.length+1)) :
    Supported d (footprint w is) (localJoint u v D U V A B is i j) := by
  have hb : 0 ≤ bias is.length := by unfold bias; positivity
  have ht := joint_error (p := fun i => piece v u (D i) (U i) (V i) (A i) (B i))
    (r := fun i => rowFace v (D i) (U i) (B i)) hs
    (fun x hx => patch_row (h x hx) he hr hsr hse)
    (mul_nonneg (le_trans zero_le_one (price_ge _)) he) _ _ hb hb le_rfl le_rfl i j
  exact sup_smul _ (sup_smul _ ht.support)

theorem keep_inside {s t : Finset S} (hst : s ⊆ t) (X : Alg d) :
    keep d s (keep d t X) = keep d s X := by rw [keep_inter,Finset.inter_eq_left.mpr hst]

theorem keep_quad {T : Alg d} (ht : Supported d v T) (X : Alg d) :
    quad (keep d v X) T = quad X T := shadow_quad _ ht


end TwoD.B
