import LaneB.CutMarginals
import LaneB.Reroute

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

variable {s t u : Finset S} {X Y : Alg d}

/- Conditional expectations in the normalized trace. Arbitrary trace tests
   are useful here, since the contractions need not start out Hermitian. -/
theorem by_traces {X Y : Op ι} (ht : ∀ T : Op ι, trace (X*T) = trace (Y*T)) : X = Y := by
  ext i j
  simpa [Matrix.trace,Matrix.mul_apply,Matrix.single,ite_and] using ht (Matrix.single j i 1)

theorem keep_pair (s : Finset S) (X Y : Alg d) :
    trace (keep d s X * Y) = trace (X * keep d s Y) := avg_pair _ _ _

theorem inside_pair (hs : Supported d s Y) (X : Alg d) :
    trace (keep d s X * Y) = trace (X*Y) := by rw [keep_pair,keep_fixed hs]

theorem keep_eq_of_trace (ht : ∀ T : Alg d, Supported d s T → trace (X*T) = trace (Y*T)) :
    keep d s X = keep d s Y := by
  apply by_traces
  intro T
  rw [keep_pair,keep_pair,ht _ (keep_support s T)]

theorem keep_cycle (ht : Supported d t X) (hd : Disjoint s t) (Y : Alg d) :
    keep d s (X*Y) = keep d s (Y*X) := by
  refine keep_eq_of_trace fun T hT => ?_
  rw [trace_mul_cycle,((supported_prod _ _ _ _ hT ht).2 hd).eq,trace_mul_cycle X T Y]

theorem keep_monotone (d : Sites S) (s : Finset S) : Monotone (keep d s) := by
  intro A B hab
  rw [← sub_nonneg,← map_sub]
  exact (keep_pos d s _ (sub_nonneg.mpr hab).posSemidef).nonneg

theorem keep_identity (d : Sites S) (s : Finset S) : keep d s 1 = 1 :=
  keep_fixed (sup_one d s)

theorem keep_both (hs : Supported d s X) (ht : Supported d t X) : Supported d (s ∩ t) X := by
  have he := keep_support (s ∩ t) X
  rwa [← keep_inter,keep_fixed ht,keep_fixed hs] at he

theorem keep_cancel (hs : Supported d t X) (hd : Disjoint s t) (Y : Alg d) :
    keep d s (amp X Y) = keep d s (Xᴴ*X*Y) := by
  rw [amp,← keep_cycle (sup_star hs) hd,mul_assoc]

theorem keep_positive_product (hs : Supported d t X) (hd : Disjoint s t)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) : 0 ≤ keep d s (X*Y) := by
  let T := CFC.sqrt X
  have hh : Tᴴ*T = X := by
    rw [show Tᴴ = T from (CFC.sqrt_nonneg _).isSelfAdjoint]
    exact CFC.sqrt_mul_sqrt_self _ hx
  rw [← show keep d s (amp T Y) = keep d s (X*Y) by
    rw [keep_cancel (sqrt_support hs) hd,hh]]
  exact (keep_pos d _ _ (hy.posSemidef.mul_mul_conjTranspose_same _)).nonneg

theorem span_union {s t u : Finset S} (hs : s ∪ t ⊆ u) (hx : Supported d s X)
    (hy : Supported d t Y) : Supported d u (X*Y) :=
  supported_mono hs (supported_prod _ _ _ _ hx hy).1

theorem one_support (d : Sites S) (X : Alg d) : Supported d Finset.univ X :=
  support_iff_miss.mpr fun _ hx => (hx (Finset.mem_univ _)).elim

theorem commute_of (hs : Supported d s X) (ht : Supported d t Y) (hd : Disjoint s t) :
    Commute X Y := (supported_prod _ _ _ _ hs ht).2 hd

theorem keep_pair_product {s₁ s₂ : Finset S} (u : Finset S)
    (hd : Disjoint s₁ s₂) (hs : Supported d s₁ X) (ht : Supported d s₂ Y) :
    keep d u (X*Y) = keep d u X*keep d u Y := keep_product u hd hs ht

end TwoD.X
