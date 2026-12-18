import LaneB.BarrierStrip
import LaneB.MatrixBall
import LaneB.Quartic
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open Complex.HadamardThreeLines

def StripBound (f : ℂ → Op ι) (c : ℝ) :=
  Differentiable ℂ f ∧ BddAbove ((norm ∘ f) '' verticalClosedStrip 0 (1/2)) ∧
  ∀ z : ℂ, z.re = 0 ∨ z.re = 1/2 →
    ‖f z‖ ≤ Real.exp (c * (Real.exp |z.im| * |z.im|))

def diskError (c : ℝ) := Real.exp 1 * (2*diskCost*c)

theorem diskError_pos {c : ℝ} (hc : 0 < c) : 0 < diskError c :=
  mul_pos (Real.exp_pos _) (mul_pos (mul_pos (by norm_num) diskCost_pos) hc)

theorem polar_disk {f : ℂ → Op ι} {c : ℝ} (hf : StripBound f c) (hc : 0 < c)
    (hc' : 2*diskCost*c ≤ 1)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (1/2)) :
    ∀ z ∈ Metric.ball (x:ℂ) (width x / 2), ‖f z‖^2 ≤ 1 + diskError c * Real.sqrt (width x) := by
  intro z hz
  have hd := diskCost_pos
  have he := strip_majorize hf.1 hf.2.1 hc.le hf.2.2 (Set.Ioo_subset_Icc_self (width_disk hx hz).1)
  apply (pow_le_pow_left₀ (norm_nonneg _) he 2).trans
  rw [← Real.exp_nat_mul,Nat.cast_ofNat]
  have hu : 2 * (16 * c * (barrier z).re) ≤ 2*diskCost*c * Real.sqrt (width x) := by
    linarith [mul_le_mul_of_nonneg_left (barrier_disk hx hz) hc.le]
  apply (Real.exp_le_exp.mpr hu).trans
  have hw : Real.sqrt (width x) ≤ 1 :=
    Real.sqrt_le_one.mpr ((min_le_left _ _).trans (by linarith [hx.2]))
  have hp := exp_small (by positivity : 0 ≤ 2*diskCost*c * Real.sqrt (width x))
    ((mul_le_of_le_one_right (by positivity) hw).trans hc')
  unfold diskError
  linarith

theorem polar_width {f g : ℂ → Op ι} {c : ℝ} (hf : StripBound f c) (hg : StripBound g c)
    (hi : ∀ z, g z * f z = 1) (hc : 0 < c) (hc' : 2*diskCost*c ≤ 1) :
    WidthBound f (12 * Real.sqrt (diskError c)) := by
  intro x hx
  have hw := width_pos hx
  have ha := diskError_pos hc
  have hr : 0 < width x / 2 := by positivity
  have hh := matrix_deriv hf.1 hr (by positivity : 0 < diskError c * Real.sqrt (width x))
    (polar_disk hf hc hc' hx) (hi _) (polar_disk hg hc hc' hx _ (Metric.mem_ball_self hr))
  rw [le_div_iff₀ hr, Real.sqrt_mul ha.le] at hh
  linarith

theorem polar_distance {f g : ℂ → Op ι} {c : ℝ} (hf : StripBound f c) (hg : StripBound g c)
    (hi : ∀ z, g z * f z = 1) (hc : 0 < c) (hc' : 2*diskCost*c ≤ 1) :
    ‖f (1/2) - f 0‖ ≤ 96 * Real.sqrt (diskError c) := by
  exact (quartic_distance hf.1 (by positivity) (polar_width hf hg hi hc hc')).trans_eq (by ring)

end TwoD.B
