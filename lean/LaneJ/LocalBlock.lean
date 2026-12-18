import LaneJ.Batch

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {s t u v : Finset S} {A B X Y : Alg d}
variable {I : Type} {w : I → Finset S} {is : List I}

variable {D U V A' B' : I → Alg d} {e r : ℝ}
set_option maxHeartbeats 1200000

def labelPay (D U : I → Alg d) (is : List I) (i : Fin (is.length+1)) :=
  unitWeight is.length • pay D U is i

def localJoint (u v : Finset S) (D U V A B : I → Alg d) (is : List I) :=
  table is.length (is.map fun i => piece v u (D i) (U i) (V i) (A i) (B i))

theorem local_transpose (u v : Finset S) (D U V A B : I → Alg d)
    (is : List I) (i j : Fin (is.length+1)) :
    localJoint u v D U V A B is i j = localJoint v u D V U B A is j i := by
  have h : is.map (fun x => piece u v (D x) (V x) (U x) (B x) (A x)) =
      (is.map (fun x => piece v u (D x) (U x) (V x) (A x) (B x))).map flipTile := by
    rw [List.map_map]; rfl
  rw [localJoint,localJoint,h,table,table,joint_flip]

theorem left_table (hs : is.Pairwise fun i j => Disjoint (w i) (w j))
    (h : ∀ i ∈ is, PatchPair (w i) v u e r (D i) (U i) (V i) (A' i) (B' i))
    (he : 0 ≤ e) (hr : 0 ≤ r) (hsr : price is.length*r ≤ 1) (hse : price is.length*e ≤ 1)
    (i : Fin (is.length+1)) :
    Close (cost (price is.length*e) is.length)
      (∑ j, keep d v (localJoint u v D U V A' B' is i j)) (labelPay D U is i) := by
  have ht := table_row (p := fun i => piece v u (D i) (U i) (V i) (A' i) (B' i))
    (q := fun i => side v (D i) (U i) (B' i)) hs
    (fun x hx => patch_row (h x hx) he hr hsr hse)
    (mul_nonneg (le_trans zero_le_one (price_ge _)) he) i
  rw [pay_eq] at ht
  exact ht

theorem local_positive (hs : is.Pairwise fun i j => Disjoint (w i) (w j))
    (h : ∀ i ∈ is, PatchPair (w i) v u e r (D i) (U i) (V i) (A' i) (B' i))
    (he : 0 ≤ e) (hr : 0 ≤ r) (hsr : price is.length*r ≤ 1) (hse : price is.length*e ≤ 1)
    (i j : Fin (is.length+1)) :
    (localJoint u v D U V A' B' is i j).PosSemidef ∧
    (labelPay D U is i).PosSemidef := by
  have hb : 0 ≤ bias is.length := by unfold bias; positivity
  have ht := joint_error (p := fun i => piece v u (D i) (U i) (V i) (A' i) (B' i))
    (r := fun i => side v (D i) (U i) (B' i)) hs
    (fun x hx => patch_row (h x hx) he hr hsr hse)
    (mul_nonneg (le_trans zero_le_one (price_ge _)) he) _ _ hb hb le_rfl le_rfl i j
  rw [pay_eq] at ht
  have h0 := (unit_pos is.length).le
  exact ⟨((Matrix.nonneg_iff_posSemidef.mp ht.pos).smul h0).smul h0,
    (Matrix.nonneg_iff_posSemidef.mp ht.estimate.pt).smul h0⟩

theorem pay_total (hs : is.Pairwise fun i j => Disjoint (w i) (w j))
    (hw : ∀ i ∈ is, Supported d (w i) (U i))
    (hd : ∀ i ∈ is, keep d u (U i) = D i) :
    ∑ i, keep d u (labelPay D U is i) = (is.map D).prod := by
  simp only [labelPay,map_smul, (fun i => (pay_trace hs hw hd i).2)]
  rw [← Finset.sum_smul,unit_sum',one_smul]

theorem pay_fixed (hs : is.Pairwise fun i j => Disjoint (w i) (w j))
    (h : ∀ i ∈ is, PatchPair (w i) v u e r (D i) (U i) (V i) (A' i) (B' i))
    (i : Fin (is.length+1)) : keep d v (labelPay D U is i) = labelPay D U is i := by
  have ht (x) (hx : x ∈ is) : Supported d (w x ∩ v) (U x) := by
    have hw := h x hx
    have he : keep d (w x ∩ v) (U x) = U x := by
      rw [← keep_inter,hw.fu,keep_fixed hw.su]
    exact he ▸ keep_support _ _
  have hp : is.Pairwise fun i j => Disjoint (w i ∩ v) (w j ∩ v) :=
    hs.imp fun hij => hij.mono Finset.inter_subset_left Finset.inter_subset_left
  have hm := (pay_trace (w := fun x => w x ∩ v) (u := u) (D := D) hp ht
    (fun x hx => (h x hx).du) i).1
  apply keep_fixed
  apply supported_mono _ (sup_smul _ hm)
  intro x hx
  obtain ⟨a,_,ha⟩ := (mem_footprint _ _ _).mp hx
  exact (Finset.mem_inter.mp ha).2

def labelPr (m : ℕ) (z : ℝ) : Option (Fin (m+1)) → ℝ
  | none => 4*z
  | some _ => (1-4*z)*unitWeight m

def award (D U : I → Alg d) (is : List I) : Option (Fin (is.length+1)) → Alg d
  | none => (is.map D).prod
  | some i => pay D U is i

theorem labelPr_total (m : ℕ) (z : ℝ) : ∑ i, labelPr m z i = 1 := by
  rw [Fintype.sum_option]
  simp only [labelPr,← Finset.mul_sum,unit_sum']
  ring

theorem labelPr_pos {z : ℝ} (hz : 0 ≤ z) (ht : z < 1/8) (m : ℕ) (i) :
    0 ≤ labelPr m z i := by
  cases i with
  | none => exact mul_nonneg (by norm_num) hz
  | some i => exact mul_nonneg (by linarith) (unit_pos _).le

theorem award_marked (D U : I → Alg d) (is : List I) (z : ℝ) (i : Option (Fin (is.length+1))) :
    marked z (is.map D).prod (labelPay D U is) i = labelPr is.length z i • award D U is i := by
  cases i with
  | none => rfl
  | some i => exact (mul_smul _ _ _).symm

theorem award_support (hs : is.Pairwise fun i j => Disjoint (w i) (w j))
    (hw : ∀ i ∈ is, Supported d (w i) (U i))
    (hd : ∀ i ∈ is, keep d u (U i) = D i) (i : Option (Fin (is.length+1))) :
    Supported d (footprint w is) (award D U is i) := by
  cases i with
  | none =>
    refine word_support _ (fun i hi => ?_)
    rw [← hd i hi]
    exact keep_restrict _ (hw i hi)
  | some i => exact (pay_trace hs hw hd i).1

end TwoD.J
