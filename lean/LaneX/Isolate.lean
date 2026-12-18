import LaneX.Region
import LaneX.Undo
import LaneB.Bands

noncomputable section
open Matrix Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.X
open TwoD.B
open TwoD.J (Mesh Slots doubled drawn route layers original)

set_option linter.unusedSectionVars false

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z m : ℕ} {r J β C c A B H Q q : ℝ} {t : PerRates}

set_option maxHeartbeats 480000


open TwoD.J (quadrant corner)
set_option maxHeartbeats 650000
variable {i : Torus n} {b : Bool} {v w : Finset (Torus L)}

theorem trans_norm_le (V : Op ι) : ‖Vᵀ‖ ≤ ‖V‖ := by
  refine norm_of_co_gram _ _ (norm_nonneg _) ?_
  rw [← rev_adj,← transpose_mul]
  have ht := gram_bound V ‖V‖ le_rfl
  rw [Matrix.le_iff] at ht ⊢
  simpa only [transpose_sub,transpose_smul,transpose_one] using ht.transpose

theorem trans_herm {V : Op ι} (hv : V.IsHermitian) : Vᵀ.IsHermitian :=
  (rev_adj V).symm.trans (congrArg Matrix.transpose hv.eq)

def isolate (F : Interaction e) (v w : Finset (Torus L)) : Interaction e where
  count := F.count
  supp j := if confinedTerm v (F.supp j) ∨ confinedTerm w (F.supp j) then F.supp j else ∅
  term j := if confinedTerm v (F.supp j) then (F.term j)ᵀ else
    if confinedTerm w (F.supp j) then F.term j else 0
  herm j := by split_ifs; exact trans_herm (F.herm j); exact F.herm j; exact isHermitian_zero
  localTerm j := by
    change Supported e _ _
    by_cases h : confinedTerm v (F.supp j)
    · simp only [h,true_or,ite_true]
      exact sup_t (F.localTerm j)
    by_cases h' : confinedTerm w (F.supp j)
    · simp only [h,h',or_true,ite_true,ite_false]; exact F.localTerm j
    · simp only [h,h',false_or,ite_false]; exact sup_zero e _

theorem isolate_sub (F : Interaction e) (v w : Finset (Torus L)) (j : Fin F.count) :
    (isolate F v w).supp j ⊆ F.supp j := by
  dsimp only [isolate]
  split
  · exact Finset.Subset.refl _
  · exact Finset.empty_subset _

theorem isolate_sheet (hs : Sheet d₀ r J z F) (v w : Finset (Torus L))
    (hd : (d₀:ℝ) ≤ H) (hr : r ≤ H) (hj : J ≤ H) (hz : (z:ℝ) ≤ H) :
    Sheet ⌈H⌉₊ H H ⌈H⌉₊ (isolate F v w) := by
  have h₁ : d₀ ≤ ⌈H⌉₊ := by exact_mod_cast (hd.trans (Nat.le_ceil H))
  have h₂ : z ≤ ⌈H⌉₊ := by exact_mod_cast (hz.trans (Nat.le_ceil H))
  constructor
  · intro x
    refine ⟨(hs.1 x).1.trans h₁,le_trans ?_ ((hs.1 x).2.trans h₂)⟩
    unfold incidence
    have aux {α : Type} [Fintype α] (p q : α → Prop) [DecidablePred p] [DecidablePred q]
        (h : ∀ j, p j → q j) :
        (Finset.univ.filter p).card ≤ (Finset.univ.filter q).card :=
      Finset.card_le_card fun j hj => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,h j (Finset.mem_filter.mp hj).2⟩
    exact @aux (Fin F.count) _ _ _ (fun j => Finset.decidableMem x ((isolate F v w).supp j))
      (fun j => Finset.decidableMem x (F.supp j)) (fun j hj => isolate_sub F v w j hj)
  · intro j
    have hi := isolate_sub F v w j
    refine ⟨?_,fun _ hx _ hy => ((hs.2 j).2 _ (hi hx) _ (hi hy)).trans hr⟩
    dsimp only [isolate]
    split_ifs
    · exact (trans_norm_le _).trans ((hs.2 j).1.trans hj)
    · exact (hs.2 j).1.trans hj
    · rw [norm_zero]; exact (Nat.cast_nonneg _).trans hd

theorem isolate_quadrants (hh : 0 < h) (hs : Sheet d₀ r J z F) (hr : ⌈r⌉₊ ≤ h)
    (hv : v ⊆ sector g i (!b)) (hw : w ⊆ sector g i b) (p : Fin (isolate F v w).count) :
    (isolate F v w).supp p ⊆ v ∪ w ∧ ∀ x ∈ (isolate F v w).supp p,
      ∀ y ∈ (isolate F v w).supp p, quadrant (corner g i) x = quadrant (corner g i) y := by
  dsimp only [isolate]
  split
  · next he =>
    rcases he with h₁|h₂
    · exact ⟨h₁.2.trans Finset.subset_union_left,fun _ hx _ hy =>
        same_quadrant hh hs hr (h₁.2.trans hv) hx hy⟩
    · exact ⟨h₂.2.trans Finset.subset_union_right,fun _ hx _ hy =>
        same_quadrant hh hs hr (h₂.2.trans hw) hx hy⟩
  · simp

theorem isolate_energy (F : Interaction e) (hd : Disjoint v w) :
    energy (isolate F v w) = (insideH F v)ᵀ + insideH F w := by
  unfold energy insideH part
  rw [transpose_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [isolate]
  unfold confinedTerm
  split_ifs <;> simp
  rename_i h₁ h₂
  exact (confined_exclusive hd h₁ h₂).elim

theorem isolate_local (F : Interaction e) (hd : Disjoint v w) :
    Supported e (v ∪ w) (energy (isolate F v w)) := by
  rw [isolate_energy F hd]
  exact sup_add (supported_mono Finset.subset_union_left (sup_t (inside_local F _)))
    (supported_mono Finset.subset_union_right (inside_local F _))

theorem isolate_G (F : Interaction e) (hd : Disjoint v w) :
    boltz (1/2) (energy (isolate F v w)) = (blockG F v)ᵀ * blockG F w := by
  rw [isolate_energy F hd,half_sum (commute_of (sup_t (inside_local F _)) (inside_local F _) hd)]
  simp only [blockG,boltz,← transpose_smul,Matrix.exp_transpose]

end TwoD.X
