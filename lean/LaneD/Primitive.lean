import LaneD.Entropy
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Schwarz
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 400000

open Complex

def vertical (x y : ℝ) : ℂ := x + (y:ℂ)*I

@[simp] theorem vertical_re (x y : ℝ) : (vertical x y).re = x := by simp [vertical]

@[simp] theorem vertical_im (x y : ℝ) : (vertical x y).im = y := by simp [vertical]

theorem vertical_cont (x : ℝ) : Continuous (vertical x) := by unfold vertical; fun_prop

theorem vertical_add (x y t : ℝ) : vertical x (y+t) = vertical x y + t*I := by
  simp [vertical,add_mul,add_assoc]

theorem vertical_id (z : ℂ) : vertical z.re z.im = z := re_add_im z

theorem vertical_integral {f F : ℂ → ℂ} (hf : Continuous f)
    (hd : ∀ z, HasDerivAt F (f z) z) (z : ℂ) (t : ℝ) :
    (∫ y : ℝ in z.im..z.im+t, f (vertical z.re y) * I) = F (z+t*I) - F z := by
  have hv (y : ℝ) : HasDerivAt (fun w : ℂ => (z.re:ℂ)+w*I) I y := by
    simpa using ((hasDerivAt_id' (y:ℂ)).mul_const I).const_add (z.re:ℂ)
  have he (y : ℝ) : HasDerivAt (fun w => F (vertical z.re w))
      (f (vertical z.re y) * I) y :=
    ((hd (vertical z.re y)).comp (y:ℂ) (hv y)).comp_ofReal
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => he y)
    (((hf.comp (vertical_cont z.re)).mul continuous_const).intervalIntegrable _ _),
    vertical_add,vertical_id]

theorem vertical_diff {f F : ℂ → ℂ} (hf : OnStrip 0 (1/2) f)
    (hd : ∀ z, HasDerivAt F (f z) z) (t : ℝ) :
    OnStrip 0 (1/2) (fun z => F (z+t*I)-F z) := by
  obtain ⟨B,hb,hB⟩ := hf.2
  refine ⟨fun z => ((hd (z+t*I)).comp_add_const z _).differentiableAt.sub
    (hd z).differentiableAt,B * |t|,by positivity,fun z a b => ?_⟩
  dsimp only
  rw [← vertical_integral hf.1.continuous hd]
  have h (y : ℝ) : ‖f (vertical z.re y) * I‖ ≤ B := by
    rw [norm_mul,norm_I,mul_one]
    exact hB _ (by rwa [vertical_re]) (by rwa [vertical_re])
  simpa only [add_sub_cancel_left] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := z.im) (b := z.im+t) (fun y _ => h y)

def sideL1 (f : ℂ → ℂ) (x C : ℝ) : Prop :=
  Integrable (fun y => ‖f (vertical x y)‖) ∧ (∫ y : ℝ, ‖f (vertical x y)‖) ≤ C

theorem primitive_edge {f F : ℂ → ℂ} (hf : Continuous f)
    (hd : ∀ z, HasDerivAt F (f z) z) {x C : ℝ} (h : sideL1 f x C)
    (t : ℝ) (z : ℂ) (hz : z.re = x) : ‖F (z+t*I)-F z‖ ≤ C := by
  rw [← vertical_integral hf hd,hz]
  apply intervalIntegral.norm_integral_le_integral_norm_uIoc.trans
  simp only [norm_mul,norm_I,mul_one]
  exact (setIntegral_le_integral h.1 (Eventually.of_forall fun _ => norm_nonneg _)).trans h.2

theorem primitive_bound {f F : ℂ → ℂ} (hf : OnStrip 0 (1/2) f)
    (hd : ∀ z, HasDerivAt F (f z) z) {C : ℝ} (hc : 0 < C)
    (hl : sideL1 f 0 C) (hr : sideL1 f (1/2) C)
    (t : ℝ) (z : ℂ) (hz : z.re ∈ Icc (0:ℝ) (1/2)) : ‖F (z+t*I)-F z‖ ≤ C := by
  have h := slab_three (vertical_diff hf hd t) (by norm_num)
    (primitive_edge hf.1.continuous hd hl t) (primitive_edge hf.1.continuous hd hr t) (z := z) hz
  rwa [← Real.rpow_add hc,sub_add_cancel,Real.rpow_one] at h

theorem difference_bound {f : ℂ → ℂ} (hf : OnStrip 0 (1/2) f)
    {C s : ℝ} (hc : 0 < C) (hs : 0 < s) (hs' : s ≤ 1/4)
    (hl : sideL1 f 0 C) (hr : sideL1 f (1/2) C) (v t : ℝ) :
    ‖f (vertical s v + t*I) - f (vertical s v)‖ ≤ 2*C/s := by
  obtain ⟨F,_,hF⟩ := hf.1.isExactOn_univ.with_val_at 0 0
  have hd (z : ℂ) := hF z (mem_univ _)
  let g := fun z => F (z+t*I)-F z
  let c := vertical s v
  have h (z : ℂ) (hz : z.re ∈ Icc (0:ℝ) (1/2)) : ‖g z‖ ≤ C :=
    primitive_bound hf hd hc hl hr t z hz
  have hmaps : MapsTo g (Metric.ball c s) (Metric.closedBall (g c) (2*C)) := by
    intro z hz
    have hcs : c.re = s := vertical_re _ _
    have ha := (abs_re_le_norm (z-c)).trans_lt (show ‖z-c‖ < s by
      rwa [Metric.mem_ball,dist_eq_norm] at hz)
    rw [sub_re,hcs,abs_lt] at ha
    rw [Metric.mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h z ⟨by linarith,by linarith⟩)
      (h c ⟨by linarith,by linarith⟩))
  have he := norm_deriv_le_div_of_mapsTo_ball
    (vertical_diff hf hd t).1.differentiableOn hmaps hs
  rwa [(((hd (c+t*I)).comp_add_const c _).fun_sub (hd c)).deriv] at he

/-- Interpolate edge L¹ bounds using vertical translates of a primitive.
The interval between translates can be arbitrarily long. -/
theorem strip_l1 {f : ℂ → ℂ} (hf : OnStrip 0 (1/2) f)
    {C s : ℝ} (hc : 0 < C) (hs : 0 < s) (hs' : s ≤ 1/4)
    (hl : sideL1 f 0 C) (hr : sideL1 f (1/2) C)
    (hi : Integrable (fun y => ‖f (vertical s y)‖)) (v : ℝ) :
    ‖f (vertical s v)‖ ≤ 2*C/s := by
  by_contra! h
  let δ := ‖f (vertical s v)‖ - 2*C/s
  have hδ : 0 < δ := sub_pos.mpr h
  have hg : Integrable (fun _ : ℝ => δ) := by
    apply hi.mono' aestronglyMeasurable_const
    refine Eventually.of_forall fun t => ?_
    rw [Real.norm_of_nonneg hδ.le]
    have hb := difference_bound hf hc hs hs' hl hr v (t-v)
    rw [← vertical_add,add_sub_cancel] at hb
    have hw := norm_sub_norm_le (f (vertical s v)) (f (vertical s t))
    rw [norm_sub_rev] at hw
    unfold δ
    linarith
  have hfin := (integrable_const_iff_isFiniteMeasure hδ.ne').mp hg
  exact hfin.measure_univ_lt_top.ne Real.volume_univ

end TwoD.D
