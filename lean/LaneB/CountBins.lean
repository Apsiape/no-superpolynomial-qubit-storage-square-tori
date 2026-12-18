import LaneB.Prune
import LaneB.Budget
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J : ℝ} {τ : Type} [Fintype τ]

def PerBin (b : τ → ℕ) (I : Finset τ) (N : ℕ) :=
  ∀ m, (I.filter fun i => b i = m).card ≤ N

def binCost (r J : ℝ) (N : ℕ) := (N:ℝ) * (((2*⌈r⌉₊+1)^2 : ℕ) : ℝ) * |J|

theorem binCost_nn (r J : ℝ) (N : ℕ) : 0 ≤ binCost r J N := by unfold binCost; positivity

theorem prune_bin {h : Interaction e} (hh : Sheet d₀ r J z h)
    {I F : Finset (Fin h.count)} {b : Fin h.count → ℕ} {N : ℕ}
    (hN : PerBin b I N) (hf : F ⊆ I) (a c : Fin h.count → Bool) :
    BinBound (fun i : F => b i)
      (rootMass (fun i : F => h.supp i) (fun i : F => cutTerm h a c i)) (binCost r J N) := by
  intro m
  let f (i : Fin h.count) := if b i = m then (h.supp i).card * ‖cutTerm h a c i‖ else 0
  change (∑ i : F, f i) ≤ _
  rw [show (∑ i : F, f i) = ∑ i ∈ F, f i from Finset.sum_attach F f]
  unfold f
  rw [← Finset.sum_filter]
  let T := F.filter fun i => b i = m
  let M := (2*⌈r⌉₊+1)^2
  have ht : T.card ≤ N := (Finset.card_le_card
    (show T ⊆ I.filter (fun i => b i = m) from fun i hi =>
      Finset.mem_filter.mpr ⟨hf (Finset.mem_filter.mp hi).1,(Finset.mem_filter.mp hi).2⟩)).trans (hN m)
  calc
    _ ≤ ∑ _i ∈ T, (M:ℝ) * |J| := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hm : (h.supp i).card ≤ M := ((sheet_bounded one_pos hh).2 i).1
      exact mul_le_mul (Nat.cast_le.mpr hm)
        (((pruned_term_norm h a c i).trans (hh.2 i).1).trans (le_abs_self J)) (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,binCost,mul_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (by positivity)

theorem count_by_site {h : Interaction e} (hh : Sheet d₀ r J z h)
    {I : Finset (Fin h.count)} {b : Fin h.count → ℕ} {N : ℕ}
    (s : ℕ → Finset (Torus L)) (hs : ∀ m, (s m).card ≤ N)
    (ht : ∀ i ∈ I, ∃ x ∈ s (b i), x ∈ h.supp i) : PerBin b I (N*z) := by
  intro m
  let f (x : Torus L) := Finset.univ.filter fun i => x ∈ h.supp i
  have he : (I.filter fun i => b i = m) ⊆ (s m).biUnion f := by
    intro i hi
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hi
    obtain ⟨x,hx,hx'⟩ := ht i h1
    rw [h2] at hx
    exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx'⟩⟩
  apply (Finset.card_le_card he).trans
  apply Finset.card_biUnion_le.trans
  apply (Finset.sum_le_sum (g := fun _ => z) fun x _ => (hh.1 x).2).trans
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hs m)


end TwoD.B
