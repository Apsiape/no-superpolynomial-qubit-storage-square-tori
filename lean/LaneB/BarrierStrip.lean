import LaneB.Barrier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open Complex.HadamardThreeLines

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

def damping (c : ℝ) (z : ℂ) := Complex.exp (-((16*c:ℝ):ℂ) * barrier z)

theorem damping_norm (c : ℝ) (z : ℂ) : ‖damping c z‖ = Real.exp (-(16*c)*(barrier z).re) := by
  simp [damping,Complex.norm_exp,Complex.mul_re]

theorem damping_diff (c : ℝ) (f : ℂ → E) (hf : Differentiable ℂ f) :
    DiffContOnCl ℂ (fun z => damping c z • f z) (verticalStrip 0 (1/2)) := by
  have hsub : closure (verticalStrip 0 (1/2)) ⊆ verticalClosedStrip 0 (1/2) :=
    closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
      (isClosed_Icc.preimage Complex.continuous_re)
  constructor
  · intro z hz
    have he : DifferentiableAt ℂ (damping c) z :=
      ((differentiableAt_const _).mul (barrier_diff hz)).cexp
    exact (he.smul (hf z)).differentiableWithinAt
  · intro z hz
    have he : ContinuousAt (damping c) z :=
      (continuousAt_const.mul (barrier_cont (hsub hz))).cexp
    exact (he.smul (hf z).continuousAt).continuousWithinAt

theorem strip_majorize {f : ℂ → E} (hf : Differentiable ℂ f)
    (hb : BddAbove ((norm ∘ f) '' verticalClosedStrip 0 (1/2)))
    {c : ℝ} (hc : 0 ≤ c)
    (he : ∀ z : ℂ, z.re = 0 ∨ z.re = 1/2 →
      ‖f z‖ ≤ Real.exp (c * (Real.exp |z.im| * |z.im|)))
    {z : ℂ} (hz : z.re ∈ Set.Icc 0 (1/2)) :
    ‖f z‖ ≤ Real.exp (16*c*(barrier z).re) := by
  let g := fun z => damping c z • f z
  have h1 : BddAbove ((norm ∘ g) '' verticalClosedStrip 0 (1/2)) := by
    obtain ⟨B,hB⟩ := hb
    refine ⟨B,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    have hw' : ‖f w‖ ≤ B := hB ⟨w,hw,rfl⟩
    change ‖damping c w • f w‖ ≤ B
    rw [norm_smul,damping_norm]
    apply le_trans _ hw'
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (barrier_positive hw)))
  have h2 (w : ℂ) (hw : w.re = 0 ∨ w.re = 1/2) : ‖g w‖ ≤ 1 := by
    have hm : w.re ∈ Set.Icc 0 (1/2) := by rcases hw with h|h <;> rw [h] <;> constructor <;> norm_num
    unfold g
    rw [norm_smul,damping_norm]
    apply (mul_le_mul_of_nonneg_left (he w hw) (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_one_iff]
    linarith [mul_le_mul_of_nonneg_left (barrier_edge hm) hc]
  have h3 := norm_le_interp_of_mem_verticalClosedStrip' (z := z)
    (by norm_num : (0:ℝ) < 1/2) hz (damping_diff c f hf) h1
    (fun w hw => h2 w (.inl hw)) (fun w hw => h2 w (.inr hw))
  change ‖damping c z • f z‖ ≤ _ at h3
  rw [norm_smul,damping_norm,Real.one_rpow,Real.one_rpow,mul_one,neg_mul,
    Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _),mul_one] at h3
  exact h3

def diskCost := 128 * Real.cosh 1

theorem diskCost_pos : 0 < diskCost := mul_pos (by norm_num) (Real.cosh_pos _)

theorem barrier_disk {x : ℝ} (hx : x ∈ Set.Ioo 0 (1/2)) {z : ℂ}
    (hz : z ∈ Metric.ball (x:ℂ) (width x / 2)) :
    16*(barrier z).re ≤ diskCost * Real.sqrt (width x) := by
  obtain ⟨hr,hi,hn⟩ := width_disk hx hz
  have he := (Complex.re_le_norm _).trans (barrier_bounds (Set.Ioo_subset_Icc_self hr)).2
  have hc : Real.cosh z.im ≤ Real.cosh 1 := Real.cosh_le_cosh.mpr (by simpa using hi)
  have hs : Real.sqrt ‖middle z‖ ≤ 2*Real.sqrt (width x) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (norm_nonneg _),mul_pow,Real.sq_sqrt (width_pos hx).le]
    linarith [width_pos hx]
  have h := mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ) ≤ 4)) hs
    (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (Real.cosh_pos _).le)
  unfold diskCost
  linarith

end TwoD.B
