import LaneJ.Marked

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

open Real
variable {n j : ℕ} {I : Type} [Fintype I] {a b q : ℝ}
set_option maxHeartbeats 900000


/- CHECK C3. Work pointwise in the ordered times, allowing the
   alphabet, radii and costs to depend on the slot. The marked slot can
   be any occurrence of the maximum. No bound on the other letters'
   radii is retained when summing the majorant. -/
def markCost (q : ℝ) (j i : ℕ) := if j < i then exp (q*(i:ℝ)) else 0

theorem mark_nn (q : ℝ) (j i : ℕ) : 0 ≤ markCost q j i := by
  unfold markCost
  split <;> positivity

theorem charge_word (r : Fin (n+1) → ℕ) (q : ℝ) (j : ℕ) :
    markCost q j (Finset.univ.sup r) ≤ ∑ i, markCost q j (r i) := by
  obtain ⟨i,_,he⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty r
  rw [he]
  by_cases hi : j < r i
  · rw [markCost,ite_eq_left hi]
    exact mark_max r q j i hi
  · rw [markCost,ite_eq_right hi]
    exact Finset.sum_nonneg fun _ _ => mark_nn _ _ _

theorem constant_prod_le {f : I → ℝ} (U : Finset I) (hf : ∀ i, 0 ≤ f i)
    (hc : ∀ i, f i ≤ a) : ∏ i ∈ U, f i ≤ a^U.card := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert i U hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,pow_succ']
    exact mul_le_mul (hc _) ih (Finset.prod_nonneg fun _ _ => hf _) ((hf i).trans (hc i))

variable (r : Fin (n+1) → I → ℕ) (c : Fin (n+1) → I → ℝ)

theorem one_mark (hc : ∀ i t, 0 ≤ c i t) (ha : ∀ i, ∑ t, c i t ≤ a)
    (hb : ∀ i, ∑ t, markCost q j (r i t)*c i t ≤ b) (i : Fin (n+1)) :
    (∑ x : Fin (n+1) → I, markCost q j (r i (x i)) * ∏ u, c u (x u)) ≤ b*a^n := by
  let f := fun (u : Fin (n+1)) (t : I) => (if u = i then markCost q j (r u t) else 1)*c u t
  have he : (∑ x : Fin (n+1) → I, markCost q j (r i (x i)) * ∏ u, c u (x u)) =
      ∏ u, ∑ t, f u t := by
    rw [Fintype.prod_sum (κ := fun _ => I)]
    apply Finset.sum_congr rfl
    intro x _
    simp only [f,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true]
  rw [he,← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hi : ∑ t, f i t ≤ b := by simpa only [f,ite_true] using hb i
  have hn (u) : 0 ≤ ∑ t, f u t := by
    refine Finset.sum_nonneg fun t _ => mul_nonneg ?_ (hc u t)
    split
    · exact mark_nn .. 
    · exact zero_le_one
  refine mul_le_mul hi ?_ (Finset.prod_nonneg fun u _ => hn u) ((hn i).trans hi)
  have hh := constant_prod_le (Finset.univ.erase i) (fun u => Finset.sum_nonneg (fun t _ => hc u t)) ha
  rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,
    Nat.add_sub_cancel] at hh
  refine le_trans (le_of_eq (Finset.prod_congr rfl ?_)) hh
  intro u hu
  simp only [f,ite_eq_right (Finset.mem_erase.mp hu).1,one_mul]

def orderedCost (q : ℝ) (j : ℕ) :=
  ∑ x : Fin (n+1) → I, markCost q j (Finset.univ.sup fun i => r i (x i)) * ∏ i, c i (x i)

theorem ordered_bound (hc : ∀ i t, 0 ≤ c i t) (ha : ∀ i, ∑ t, c i t ≤ a)
    (hb : ∀ i, ∑ t, markCost q j (r i t)*c i t ≤ b) :
    orderedCost r c q j ≤ ((n:ℝ)+1)*b*a^n := by
  have he (x : Fin (n+1) → I) := mul_le_mul_of_nonneg_right
    (charge_word (fun i => r i (x i)) q j) (Finset.prod_nonneg (s := Finset.univ)
      fun i _ => hc i (x i))
  apply (Finset.sum_le_sum (s := Finset.univ) (fun x _ => he x)).trans
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply (Finset.sum_le_sum (fun i _ => one_mark r c hc ha hb i)).trans_eq
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_assoc]


theorem ordered_series {R : (n : ℕ) → Fin (n+1) → I → ℕ}
    {W : (n : ℕ) → Fin (n+1) → I → ℝ}
    (hc : ∀ n i t, 0 ≤ W n i t) (ha : ∀ n i, ∑ t, W n i t ≤ a)
    (hb : ∀ n i, ∑ t, markCost q j (R n i t)*W n i t ≤ b) :
    Summable (fun n => orderedCost (R n) (W n) q j/((n+1).factorial:ℝ)) ∧
    (∑' n, orderedCost (R n) (W n) q j/((n+1).factorial:ℝ)) ≤ b*exp a := by
  have ht := marked_sum a b
  have hn (n) : 0 ≤ orderedCost (R n) (W n) q j/((n+1).factorial:ℝ) :=
    div_nonneg (Finset.sum_nonneg (fun _ _ => mul_nonneg (mark_nn ..)
      (Finset.prod_nonneg fun _ _ => hc ..))) (by positivity)
  have hu (n) := div_le_div_of_nonneg_right (ordered_bound (R n) (W n) (hc n) (ha n) (hb n))
    (show 0 ≤ ((n+1).factorial:ℝ) by positivity)
  have hs := Summable.of_nonneg_of_le hn hu ht.summable
  exact ⟨hs,(hs.tsum_le_tsum hu ht.summable).trans_eq ht.tsum_eq⟩

end TwoD.J
