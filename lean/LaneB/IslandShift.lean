import LaneB.IslandRotation
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


variable {τ : Type} [Fintype τ]

theorem op_right {X W : Op ι} (hw : hs W = 1) : rightNorm W X ≤ ‖X‖ :=
  (hs_left X W).trans_eq (by rw [hw,mul_one])

theorem sheet_difference {U F : Matrix.unitaryGroup ι ℂ} {V : τ → Op ι} (hv : pull V 1 ≤ 1)
    {δ a : ℝ} (hd : ‖(U : Op ι) - (F : Op ι)‖ ≤ δ) {X Y W : Op ι} (hw : hs W = 1)
    (ha : 0 ≤ a) (hst : AlmostFixed V (rotate U W) a) (hx : HC X) (hy : HC Y) :
    rightNorm W (onSheet F V X - onSheet F V Y) ≤ rightNorm W (X-Y) + (2*a+8*δ) := by
  have he (A : Op ι) (h : HC A) :
      rightNorm W (onSheet U V A - onSheet F V A) ≤ 4*δ :=
    (op_right hw).trans (sheet_lip hv hd h)
  have h1 := pull_difference hv ha hst (rotate_HC U hx) (rotate_HC U hy)
  rw [← map_sub,right_rotate] at h1
  have h2 : rightNorm W (onSheet U V X - onSheet U V Y) ≤ rightNorm W (X-Y) + 2*a := by
    rw [← right_rotate U W (onSheet U V X - onSheet U V Y),map_sub,onSheet,onSheet,
      unrotate_left,unrotate_left]
    exact h1
  have ht := right_triangle W (onSheet F V X) (onSheet U V X) (onSheet F V Y)
  rw [right_reverse W (onSheet F V X) (onSheet U V X)] at ht
  linarith [he X hx,he Y hy,right_triangle W (onSheet U V X) (onSheet U V Y) (onSheet F V Y)]

theorem sheet_moves {U F : Matrix.unitaryGroup ι ℂ} {V : τ → Op ι} (hv : pull V 1 ≤ 1)
    {δ a r ε : ℝ} (hd : ‖(U : Op ι) - (F : Op ι)‖ ≤ δ) {X Y W : Op ι} (hw : hs W = 1)
    (ha : 0 ≤ a) (hst : AlmostFixed V (rotate U W) a) (hx : HC X) (hy : HC Y)
    (hn : ‖1-pull V 1‖ ≤ ε) (hr : rightNorm W (X-Y) ≤ r)
    (hc : ∀ i, Commute Y (rotate (star F) (V i))ᴴ) :
    rightNorm W (X-onSheet F V X) ≤ 2*r+ε+(2*a+8*δ) := by
  have h1 : rightNorm W (Y-onSheet F V Y) ≤ ε := by
    rw [sheet_pull,pull_move Y hc,← sheet_pull F V 1]
    apply (op_right hw).trans
    rw [show Y - Y * onSheet F V 1 = Y * (1-onSheet F V 1) by rw [mul_sub,mul_one]]
    apply (norm_mul_le _ _).trans
    apply (mul_le_of_le_one_left (norm_nonneg _) hy.2).trans
    rw [onSheet,map_one]
    have hh := rotate_norm (star F) (1-pull V 1)
    rw [map_sub,map_one] at hh
    exact hh.trans_le hn
  have h2 := sheet_difference hv hd hw ha hst hx hy
  rw [right_reverse W (onSheet F V X)] at h2
  linarith [right_triangle W X Y (onSheet F V X),right_triangle W Y (onSheet F V Y) (onSheet F V X)]

theorem sheet_preserves {F : Matrix.unitaryGroup (Config d) ℂ} {V : τ → Alg d}
    {s t : Finset S} (hs : ∀ i, Supported d s (rotate (star F) (V i))) (hd : Disjoint s t)
    {X : Alg d} (hx : Supported d tᶜ X) : Supported d tᶜ (onSheet F V X) := by
  rw [sheet_pull]
  apply supported_sum
  intro i _
  have h : s ⊆ tᶜ := fun _ h => Finset.mem_compl.mpr (Finset.disjoint_left.mp hd h)
  have hh := supported_mono h (hs i)
  exact support_pair (support_pair (supported_adjoint hh) hx) hh


end TwoD.B
