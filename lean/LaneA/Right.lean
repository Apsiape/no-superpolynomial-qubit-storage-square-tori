import LaneA.Bare
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 135000


open Complex.HadamardThreeLines

def fraction (b : Bounds) := 4 * s₀ b / (1 + 4 * s₀ b)

theorem fraction_pos (b : Bounds) : 0 < fraction b := by
  have := s₀_pos b
  unfold fraction
  positivity

theorem fraction_lt (b : Bounds) : fraction b < 1 := by
  have := s₀_pos b
  rw [fraction,div_lt_one (by positivity)]
  linarith

theorem right_strip [Nonempty ι] (b : Bounds) {K : Op ι} (hk : K.IsHermitian)
    (Y : Op ι) :
    rightNorm (G 1 K) Y ≤
      ‖kick K (s₀ b) Y‖^(1-fraction b) * ‖liftK K Y‖^(fraction b) := by
  have hpos := s₀_pos b
  have hl : ∀ z ∈ Complex.re ⁻¹' {-s₀ b}, ‖stripFun K Y 1 z‖ ≤ ‖kick K (s₀ b) Y‖ := by
    intro z hz
    change z.re = -s₀ b at hz
    apply (strip_left hk Y 1 z).trans
    rw [hz,neg_neg,norm_one,one_mul]
  have hr : ∀ z ∈ Complex.re ⁻¹' {(1/4:ℝ)}, ‖stripFun K Y 1 z‖ ≤ ‖liftK K Y‖ := by
    intro z hz
    change z.re = 1/4 at hz
    rw [stripFun,vecHS_norm,one_mul]
    rw [show ce K (-z) * Y * ce K z = move K (-z) Y by rw [move,neg_neg]]
    change hs (move K (-z) Y * G 1 K) ≤ ‖vecHS (move K (-(1/4)) Y * G 1 K)‖
    rw [move_hs_re hk,Complex.neg_re,hz,vecHS_norm]
    push_cast
    exact le_rfl
  have ha : ((0:ℂ).re - -s₀ b) / (1/4 - -s₀ b) = fraction b := by
    rw [Complex.zero_re,fraction]
    apply (div_eq_div_iff (by linarith) (by linarith)).mpr
    ring
  have hm : verticalClosedStrip (-s₀ b) (1/4) ⊆ verticalClosedStrip (-s₀ b) (1/2) :=
    Set.preimage_mono (Icc_subset_Icc le_rfl (by norm_num))
  have he := norm_le_interp_of_mem_verticalClosedStrip' (z := 0)
    (show -s₀ b < 1/4 by linarith)
    (show (0:ℂ).re ∈ Icc (-s₀ b) (1/4) by simp;linarith)
    (strip_diff K Y 1).diffContOnCl ((strip_bdd hk Y 1 (s₀ b)).mono (Set.image_mono hm)) hl hr
  rw [ha] at he
  simpa only [stripFun,neg_zero,ce_zero,one_mul,mul_one,vecHS_norm,rightNorm] using he

theorem kick_bracket (K X A : Op ι) (v : ℝ) :
    kick K v (bracket A X) = bracket (kick K v A) (kick K v X) := by
  simp only [← move_real,bracket,move_sub,move_mul]

theorem kick_scaled (H X : Op ι) (v β : ℝ) : kick (β • H) v X = kick H (v*β) X := by
  rw [← move_real,move_scaled,← Complex.ofReal_mul,move_real]

end TwoD.A

