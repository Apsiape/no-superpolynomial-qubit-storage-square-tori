import LaneB.IslandList
import LaneB.Decoupled
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [Fintype τ]

theorem right_reverse (W A B : Op ι) : rightNorm W (A-B) = rightNorm W (B-A) := by
  rw [← state_gram,← state_gram W (B-A)]
  exact gap_flip _ _ _

theorem pull_subtract (V : τ → Matrix κ ι ℂ) (X Y : Op κ) :
    pull V (X-Y) = pull V X - pull V Y := by
  simp only [pull,Matrix.mul_sub,Matrix.sub_mul,Finset.sum_sub_distrib]

theorem pull_move {V : τ → Op ι} (X : Op ι)
    (hv : ∀ i, Commute X (V i)ᴴ) : pull V X = X * pull V 1 := by
  simp only [pull,Matrix.mul_one,Matrix.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc,(hv i).eq]

def AlmostFixed (V : τ → Op ι) (W : Op ι) (a : ℝ) :=
  ∀ A : Op ι, 0 ≤ A → mass (A * pushState V (W*Wᴴ)) ≤
      mass (A * (W*Wᴴ)) + a^2 * ‖A‖

theorem pull_difference {V : τ → Op ι} (hV : pull V 1 ≤ 1) {W : Op ι}
    {a : ℝ} (ha : 0 ≤ a) (hw : AlmostFixed V W a)
    {X Y : Op ι} (hx : HC X) (hy : HC Y) :
    rightNorm W (pull V X - pull V Y) ≤ rightNorm W (X-Y) + 2*a := by
  rw [← pull_subtract]
  apply (additive_pull hV W ha hw _).trans
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left
    ((norm_sub_le _ _).trans (add_le_add hx.2 hy.2)) ha).trans_eq (by ring))

theorem pull_moves_little {V : τ → Op ι} (hV : pull V 1 ≤ 1) {W : Op ι}
    {a r ε : ℝ} (ha : 0 ≤ a) (hw : AlmostFixed V W a) (hn : hs W = 1)
    (he : ‖1-pull V 1‖ ≤ ε) {X Y : Op ι} (hx : HC X) (hy : HC Y)
    (hg : ∀ i, Commute Y (V i)ᴴ) (hr : rightNorm W (X-Y) ≤ r) :
    rightNorm W (X-pull V X) ≤ 2*r+ε+2*a := by
  have h : rightNorm W (Y-pull V Y) ≤ ε := by
    rw [pull_move Y hg,rightNorm]
    apply (hs_left _ _).trans
    rw [hn,mul_one,show Y - Y * pull V 1 = Y * (1-pull V 1) by rw [mul_sub,mul_one]]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hy.2).trans he)
  have h' := pull_difference hV ha hw hx hy
  rw [right_reverse W (pull V X)] at h'
  linarith [right_triangle W X Y (pull V X),right_triangle W Y (pull V Y) (pull V X)]

theorem island_step {V : τ → Alg d} (hV : pull V 1 ≤ 1) {W : Alg d}
    {a r ε : ℝ} (ha : 0 ≤ a) (hw : AlmostFixed V W a) (hn : hs W = 1)
    (he : ‖1-pull V 1‖ ≤ ε) {X Y : Alg d} (hx : HC X) (hy : HC Y)
    {u s : Finset S} (hs : ∀ i, Supported d u (V i))
    (hout : ∀ Z, Supported d sᶜ (pull V Z)) (hsY : Supported d uᶜ Y)
    (hr : rightNorm W (X-Y) ≤ r)
    (l : List (Finset S)) (hl : ∀ t ∈ l, t ≠ s → Disjoint t u) :
    IslandStep W X l s (2*r+ε+2*a) (2*a) := by
  have hg (i : τ) := (supported_prod _ _ _ _ hsY (supported_adjoint (hs i))).2 disjoint_compl_left
  refine ⟨pull V,fun _ => pull_HC _ hV,hout,?_,pull_moves_little hV ha hw hn he hx hy hg hr,
    fun _ => pull_difference hV ha hw hx⟩
  intro Z t ht hz
  by_cases g : t = s
  · subst t; exact hout _
  have hm : u ⊆ tᶜ := fun _ hi => Finset.mem_compl.mpr (Finset.disjoint_right.mp (hl t ht g) hi)
  apply supported_sum
  intro i _
  have hu := supported_mono hm (hs i)
  exact support_pair (support_pair (supported_adjoint hu) hz) hu


end TwoD.B
