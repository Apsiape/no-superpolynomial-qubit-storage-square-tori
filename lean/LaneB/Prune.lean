import LaneB.EchoScale
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def factorAt (a : Bool) : ℝ := if a then 1 else 0

theorem factor_dist (a b : Bool) : |factorAt a-factorAt b| ≤ 1 := by
  cases a <;> cases b <;> norm_num [factorAt]

def prune (h : Interaction d) (a : Fin h.count → Bool) : Interaction d where
  count := h.count
  supp := h.supp
  term := fun i => factorAt (a i) • h.term i
  herm := fun i => (h.herm i).smul (show IsSelfAdjoint (factorAt (a i)) by simp [IsSelfAdjoint])
  localTerm := fun i => supported_scale (h.localTerm i) _

theorem prune_sheet {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J : ℝ}
    {h : Interaction e} (hh : Sheet d₀ r J z h) (a : Fin h.count → Bool) :
    Sheet d₀ r J z (prune h a) := by
  refine ⟨hh.1,fun i => ⟨?_,(hh.2 i).2⟩⟩
  change ‖factorAt (a i) • h.term i‖ ≤ J
  rw [norm_smul,Real.norm_eq_abs]
  apply le_trans _ (hh.2 i).1
  exact mul_le_of_le_one_left (norm_nonneg _) (by cases a i <;> norm_num [factorAt])

def cutTerm (h : Interaction d) (a c : Fin h.count → Bool) (i : Fin h.count) :=
  (factorAt (c i)-factorAt (a i)) • h.term i

theorem pruned_term_norm (h : Interaction d) (a c : Fin h.count → Bool) (i : Fin h.count) :
    ‖cutTerm h a c i‖ ≤ ‖h.term i‖ := by
  rw [cutTerm,norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (factor_dist _ _)

theorem cut_herm (h : Interaction d) (a c : Fin h.count → Bool) (i : Fin h.count) :
    (cutTerm h a c i).IsHermitian :=
  (h.herm i).smul (show IsSelfAdjoint (factorAt (c i)-factorAt (a i)) by simp [IsSelfAdjoint])

theorem cut_support (h : Interaction d) (a c : Fin h.count → Bool) (i : Fin h.count) :
    Supported d (h.supp i) (cutTerm h a c i) := supported_scale (h.localTerm i) _

theorem prune_diff (h : Interaction d) {a c : Fin h.count → Bool} {I : Finset (Fin h.count)}
    (hi : ∀ i, a i ≠ c i → i ∈ I) :
    energy (prune h c) - energy (prune h a) = ∑ i : I, cutTerm h a c i := by
  have h1 : energy (prune h c) - energy (prune h a) = ∑ i, cutTerm h a c i := by
    simp only [energy,prune,cutTerm,sub_smul,Finset.sum_sub_distrib]
    rfl
  rw [h1,show (∑ i : I, cutTerm h a c i) = ∑ i ∈ I, cutTerm h a c i from
    Finset.sum_attach I (cutTerm h a c)]
  exact (Finset.sum_subset (Finset.subset_univ I) (fun i _ hi' => by
    have he := not_ne_iff.mp (mt (hi i) hi')
    simp [cutTerm,he])).symm


end TwoD.B
