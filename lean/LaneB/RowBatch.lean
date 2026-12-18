import LaneB.RowTile

/- Adapted from the accepted lane A, J4, LaneJ/Batch.lean. -/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {s t u v : Finset S} {A B X Y : Alg d}
variable {I : Type} {w : I → Finset S} {is : List I}

variable {D U V A' B' : I → Alg d} {e r : ℝ}
set_option maxHeartbeats 900000

theorem word_support (is : List I) (hs : ∀ i ∈ is, Supported d (w i) (U i)) :
    Supported d (footprint w is) (is.map U).prod := by
  induction is with
  | nil => exact sup_one d _
  | cons x xs ih =>
    exact (supported_prod _ _ _ _ (hs x (by simp)) (ih (fun y hy => hs y (by simp [hy])))).1

theorem word_pos (hs : is.Pairwise fun i j => Disjoint (w i) (w j))
    (hw : ∀ i ∈ is, Supported d (w i) (U i)) (hp : ∀ i ∈ is, 0 ≤ U i) :
    0 ≤ (is.map U).prod := by
  induction is with
  | nil => exact zero_le_one
  | cons x xs ih =>
    obtain ⟨hd,hs⟩ := List.pairwise_cons.mp hs
    have ht : ∀ i ∈ xs, Supported d (w i) (U i) := fun y hy => hw y (by simp [hy])
    exact sep_mul (footprint_sep hd) (hw x (by simp)) (word_support _ ht) (hp x (by simp))
      (ih hs ht (fun y hy => hp y (by simp [hy])))

theorem keep_word (v : Finset S) (hs : is.Pairwise fun i j => Disjoint (w i) (w j))
    (hw : ∀ i ∈ is, Supported d (w i) (U i)) :
    keep d v (is.map U).prod = (is.map (fun i => keep d v (U i))).prod := by
  induction is with
  | nil => exact keep_fixed (sup_one d _)
  | cons x xs ih =>
    obtain ⟨hd,hs⟩ := List.pairwise_cons.mp hs
    have ht : ∀ i ∈ xs, Supported d (w i) (U i) := fun y hy => hw y (by simp [hy])
    rw [List.map_cons,List.prod_cons,keep_product _ (footprint_sep hd)
      (hw x (by simp)) (word_support _ ht), ih hs ht]
    rfl

def pay (D U : I → Alg d) (is : List I) (j : ℕ) :=
  marginal (is.map fun i => (⟨D i,U i,0⟩ : Face (Alg d))) 0 j

theorem pay_eq (D U B' : I → Alg d) (v : Finset S) (is : List I) (j : ℕ) :
    marginal (is.map fun i => rowFace v (D i) (U i) (B' i)) 0 j = pay D U is j := by
  unfold pay
  induction is generalizing j with
  | nil => rfl
  | cons x xs ih =>
    simp only [rowFace] at ih ⊢
    cases j <;> simp only [List.map_cons,marginal,List.length_map,zero_smul,add_zero,ih]

theorem pay_full (D U : I → Alg d) (is : List I) :
    pay D U is is.length = (is.map U).prod := by
  unfold pay
  induction is with
  | nil => rfl
  | cons x xs ih => simp only [List.length_cons,List.map_cons,marginal,zero_smul,add_zero,ih,List.prod_cons]

theorem pay_head (D U : I → Alg d) (x : I) (is : List I) :
    pay D U (x::is) 0 = D x * (is.map U).prod := by
  rw [← pay_full D U is]
  simp only [pay,List.map_cons,marginal,List.length_map]

theorem pay_next (D U : I → Alg d) (x : I) (is : List I) (i : ℕ) :
    pay D U (x::is) (i+1) = U x * pay D U is i := by
  simp only [pay,List.map_cons,marginal,zero_smul,add_zero]

theorem pay_trace (hs : is.Pairwise fun i j => Disjoint (w i) (w j))
    (hw : ∀ i ∈ is, Supported d (w i) (U i))
    (hd : ∀ i ∈ is, keep d u (U i) = D i) (i : ℕ) :
    Supported d (footprint w is) (pay D U is i) ∧
    keep d u (pay D U is i) = (is.map D).prod := by
  induction is generalizing i with
  | nil => exact ⟨sup_one _ _,keep_fixed (sup_one d _)⟩
  | cons x xs ih =>
    obtain ⟨he,hs⟩ := List.pairwise_cons.mp hs
    have ht : ∀ i ∈ xs, Supported d (w i) (U i) := fun y hy => hw y (by simp [hy])
    have h1 := hw x (by simp)
    have h2 := hd x (by simp)
    have h3 : ∀ i ∈ xs, keep d u (U i) = D i := fun y hy => hd y (by simp [hy])
    cases i with
    | zero =>
      have hy := keep_restrict u h1
      rw [h2] at hy
      rw [pay_head,keep_product _ (footprint_sep he) hy (word_support xs ht),
        keep_word u hs ht,← h2,keep_idem,List.map_congr_left h3,List.map_cons,List.prod_cons,h2]
      exact ⟨(supported_prod _ _ _ _ hy (word_support xs ht)).1,rfl⟩
    | succ i =>
      obtain ⟨hy,hz⟩ := ih hs ht h3 i
      rw [pay_next,keep_product _ (footprint_sep he) h1 hy,hz,h2]
      exact ⟨(supported_prod _ _ _ _ h1 hy).1,rfl⟩

def unitWeight (m : ℕ) : ℝ := ((m:ℝ)+1)⁻¹

theorem unit_pos (m : ℕ) : 0 < unitWeight m := by unfold unitWeight; positivity

theorem unit_sum' (m : ℕ) : ∑ _ : Fin (m+1), unitWeight m = 1 := by
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ,
    unitWeight,mul_inv_cancel₀ (by positivity : (m:ℝ)+1 ≠ 0)]

theorem close_scale {e c : ℝ} (hc : 0 ≤ c) (h : Close e X Y) :
    Close e (c • X) (c • Y) := by
  simp only [Close,psd_iff] at *
  rw [smul_comm _ c,smul_comm (1+e) c]
  exact ⟨bound_scale hc h.1,bound_scale hc h.2⟩

def table (m : ℕ) (p : List (Tile (Alg d))) (i j : Fin (m+1)) :=
   unitWeight m • (unitWeight m • joint p (bias m) (bias m) i j)

theorem table_row {p : I → Tile (Alg d)} {q : I → Face (Alg d)}
    (hs : is.Pairwise fun i j => Disjoint (w i) (w j))
    (h : ∀ i ∈ is, Row (w i) v e (allowance is.length) (p i) (q i))
    (he : 0 ≤ e) (i : Fin (is.length+1)) :
    Close (cost e is.length) (∑ j, keep d v (table is.length (is.map p) i j))
      (unitWeight is.length • marginal (is.map q) 0 i) := by
  simp only [table,map_smul,← Finset.smul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j => keep d v (joint (is.map p) (bias is.length)
    (bias is.length) i j))]
  exact close_scale (unit_pos _).le (record_error hs h he i)

end TwoD.B
