import LaneD.ExteriorState
import LaneB.Paths
import LaneB.PatchProduct
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

def OnSites (s : Finset S) (X : Op (Config d × κ)) := ∀ i j, Supported d s (block X i j)

variable {s t : Finset S} {X Y : Op (Config d × κ)}

theorem OnSites.mono (hx : OnSites s X) (h : s ⊆ t) : OnSites t X :=
  fun i j => supported_mono h (hx i j)

theorem OnSites.mul (hx : OnSites s X) (hy : OnSites s Y) : OnSites s (X*Y) := by
  intro i j
  rw [block_product]
  exact supported_sum _ fun a _ => sup_mul (hx i a) (hy a j)

theorem OnSites.adj (hx : OnSites s X) : OnSites s Xᴴ :=
  fun i j => supported_adjoint (hx j i)

theorem OnSites.right {A : Alg d} (hx : OnSites s X) (ha : Supported d s A) :
    OnSites s (X * liftR κ A) := by
  intro i j
  rw [liftR,block_right]
  exact sup_mul (hx i j) ha

theorem outside_blocks (hx : Outside (d := d) s X) : OnSites sᶜ X := by
  intro i j
  apply support_iff_miss.mpr
  intro x h a b
  have hm : x ∈ s := by simpa using h
  have he := congrArg (fun M => block M i j)
    (hx _ (supported_mono (Finset.singleton_subset_iff.mpr hm) (unit_supported x a b))).symm.eq
  simpa only [liftR,block_left,block_right] using! he

theorem on_union {I : Type} [DecidableEq I] {t : I → Finset S}
    {u : Finset I} (hx : ∀ i, OnSites (t i)ᶜ X) : OnSites (u.biUnion t)ᶜ X := by
  intro i j
  apply support_iff_miss.mpr
  intro x h
  obtain ⟨a,_,ha⟩ := Finset.mem_biUnion.mp (show x ∈ u.biUnion t by simpa using h)
  exact support_iff_miss.mp (hx a i j) x (by simpa)

theorem on_one (s : Finset S) : OnSites (d := d) (κ := κ) s 1 := by
  intro i j
  apply support_iff_miss.mpr
  intro x _ a b
  have hh := congrArg (fun M => block M i j)
    (Commute.one_left (liftR κ (unitAt d x a b))).eq
  simpa only [liftR,block_left,block_right] using! hh

theorem trace_lift_blocks (X : Op ι) (T : Op (ι × κ)) :
    trace (liftR κ X * T) = ∑ i, trace (X * block T i i) := by
  rw [trace_block]
  simp only [liftR,block_left]

theorem trace_lift_amp {τ : Type} [Fintype τ] [DecidableEq τ]
    (φ : Op ι → Op τ) (X : Op τ) (T : Op (ι × κ)) :
    trace (liftR κ X * amplify φ T) = ∑ i, trace (X * φ (block T i i)) := by
  simp only [trace_lift_blocks,block_amplify]

theorem kron_sum_left {I : Type} [Fintype I] (X : I → Op ι) (Y : Op κ) :
    (∑ i, X i) ⊗ₖ Y = ∑ i, X i ⊗ₖ Y := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [kroneckerMap_apply,Matrix.sum_apply,Finset.sum_mul]

theorem kron_sum_right {I : Type} [Fintype I] (X : Op ι) (Y : I → Op κ) :
    X ⊗ₖ (∑ i, Y i) = ∑ i, X ⊗ₖ Y i := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [kroneckerMap_apply,Matrix.sum_apply,Finset.mul_sum]

end TwoD.D
