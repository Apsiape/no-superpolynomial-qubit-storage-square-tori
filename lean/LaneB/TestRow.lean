import LaneB.PayLoss
import LaneB.Branch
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

theorem record_close_test {X Y T : Alg d} (h : Close ε X Y) :
    boundedRel ε (quad X T) (quad Y T) := by
  unfold boundedRel
  rw [← quad_scale,← quad_scale]
  exact ⟨quad_order (psd_iff.mp h.1) T,quad_order (psd_iff.mp h.2) T⟩

theorem row_test {X : I → Alg d} {s : Finset S}
    (hs : is.Pairwise fun i j => Disjoint (w i) (w j))
    (h : ∀ i ∈ is, PatchPair (w i) v u ε η (D i) (U i) (V i) (A i) (B i))
    (he : 0 ≤ ε) (hr : 0 ≤ η) (hsr : price is.length*η ≤ 1) (hse : price is.length*ε ≤ 1)
    (i : Fin (is.length+1))
    (hx : ∀ j ∈ is, Supported d (w j) (X j))
    (hu : ∀ j ∈ is, U j = keep d v (X j)) (hsub : s ⊆ v)
    (hl : ∀ j, is[i.val]? = some j → keep d s (D j) = keep d s (U j))
    {T : Alg d} (ht : Supported d s T) :
    boundedRel (cost (price is.length*ε) is.length)
      (∑ j, quad (localJoint u v D U V A B is i j) T)
      (unitWeight is.length * quad (is.map X).prod T) := by
  have hw := fun j hj => (h j hj).su
  have hd : ∀ j ∈ is, Supported d (w j) (D j) := by
    intro j hj
    rw [← (h j hj).du]
    exact keep_restrict _ (hw j hj)
  have hy : keep d s (pay D U is i) = keep d s (is.map X).prod := by
    rw [pay_loss hs hw hd _ hl,keep_word _ hs hw,keep_word _ hs hx]
    apply congrArg List.prod
    exact List.map_congr_left (fun j hj => by rw [hu j hj,keep_inside hsub])
  have hy' : quad (pay D U is i) T = quad (is.map X).prod T := by
    rw [← keep_quad ht (pay D U is i),hy,keep_quad ht]
  have hc := record_close_test (T := T) (left_table hs h he hr hsr hse i)
  simp only [labelPay,quad_sum,keep_quad (supported_mono hsub ht),quad_scale,hy'] at hc
  exact hc

theorem record_scaled {x y z c : ℝ} (hc : 0 ≤ c) (h : boundedRel z x y) :
    boundedRel z (c*x) (c*y) := by
  unfold boundedRel
  rw [mul_left_comm (1-z),mul_left_comm (1+z)]
  exact ⟨mul_le_mul_of_nonneg_left h.1 hc,mul_le_mul_of_nonneg_left h.2 hc⟩


end TwoD.B
