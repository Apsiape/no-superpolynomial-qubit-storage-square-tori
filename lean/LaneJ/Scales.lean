import Foundation

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

open Real

def radius (h : ℝ) := √(log (10+h))
def collar (h : ℝ) : ℕ := ⌈radius h⌉₊
def width (D N : ℝ) : ℕ := ⌈D * log (2*N)⌉₊

theorem radius_top : Tendsto radius atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp
    (tendsto_atTop_mono (show ∀ x : ℝ, id x ≤ (fun y => 10+y) x from fun x => by simp [id]) tendsto_id))

theorem round_top {f : ℝ → ℝ} (h : Tendsto f atTop atTop) :
    Tendsto (fun x => ⌈f x⌉₊) atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [h.eventually (eventually_ge_atTop (n:ℝ))] with x hx
  exact_mod_cast hx.trans (Nat.le_ceil _)

theorem collar_top : Tendsto collar atTop atTop := round_top radius_top

theorem width_top {D : ℝ} (hd : 0 < D) : Tendsto (width D) atTop atTop :=
  round_top ((tendsto_log_atTop.comp
    (tendsto_id.const_mul_atTop (show (0:ℝ)<2 by norm_num))).const_mul_atTop hd)

theorem scales (c : ℝ) (hc : 0 < c) :
    Tendsto (fun h : ℝ => (log (10+h))^2 * exp (-c*√(log (10+h)))) atTop (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 c hc).comp radius_top
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with h hh
  have he : radius h ^ 2 = log (10+h) := Real.sq_sqrt (log_nonneg (by linarith))
  change (radius h)^(4:ℝ) * _ = _
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, rpow_natCast,
    show radius h^4 = (radius h^2)^2 by ring,he]
  rfl

theorem collar_decay (c : ℝ) (hc : 0 < c) :
    Tendsto (fun h : ℝ => (log (10+h))^2 * exp (-c*(collar h:ℝ))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (scales c hc)
    (Eventually.of_forall fun _ => by positivity) (Eventually.of_forall fun h => ?_)
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (Nat.le_ceil (radius h)) (by linarith))) (sq_nonneg _)

theorem radius_small (a : ℝ) :
    ∀ᶠ h in atTop, a * (collar h:ℝ) ≤ log h := by
  filter_upwards [eventually_ge_atTop (10:ℝ),
    radius_top.eventually (eventually_ge_atTop (4*|a|+1))] with h hh ht
  have h1 : 1 ≤ radius h := by linarith [abs_nonneg a]
  have hu : (collar h:ℝ) < radius h + 1 := Nat.ceil_lt_add_one (by linarith)
  have hl : radius h ^ 2 ≤ 2*log h := by
    rw [radius, Real.sq_sqrt (log_nonneg (by linarith)), two_mul, ← Real.log_mul (by linarith) (by linarith)]
    exact Real.log_le_log (by linarith) (by nlinarith)
  calc
    _ ≤ |a| * (collar h:ℝ) := by gcongr; exact le_abs_self _
    _ ≤ |a| * (2*radius h) := by gcongr; linarith
    _ ≤ log h := by nlinarith

theorem first_growth (C : ℝ) :
    ∀ᶠ h in atTop, h ^ ((2:ℝ)/3) ≤ h*exp (-C*(collar h:ℝ)) / (collar h:ℝ) := by
  filter_upwards [eventually_gt_atTop (1:ℝ),radius_small (3*(C+1)),
      collar_top.eventually (eventually_gt_atTop 0)] with h hh ht hk
  have hp : 0 < h := by linarith
  have hk' : 0 < (collar h:ℝ) := by exact_mod_cast hk
  rw [le_div_iff₀ hk']
  apply (mul_le_mul_of_nonneg_left (show (collar h:ℝ) ≤ exp (collar h) by
    linarith [Real.add_one_le_exp (collar h)]) (rpow_nonneg hp.le ((2:ℝ)/3))).trans
  rw [rpow_def_of_pos hp,← exp_add]
  conv_rhs => lhs; rw [← exp_log hp]
  rw [← exp_add,exp_le_exp]
  linarith

theorem log_below_power {r : ℝ} (hr : 0 < r) (A : ℝ) :
    ∀ᶠ h : ℝ in atTop, A * log h ≤ h^r := by
  have H := (isLittleO_log_rpow_atTop hr).bound (show 0 < (|A|+1)⁻¹ by positivity)
  filter_upwards [H,eventually_ge_atTop (1:ℝ)] with h ht hh
  rw [Real.norm_of_nonneg (log_nonneg hh),Real.norm_of_nonneg (rpow_nonneg (by linarith) r),
    inv_mul_eq_div,le_div_iff₀ (by positivity)] at ht
  exact (mul_le_mul_of_nonneg_right (show A ≤ |A|+1 by linarith [le_abs_self A])
    (log_nonneg hh)).trans (by linarith)

theorem second_decay (f : ℝ → ℝ) (hf : ∀ h, 0 ≤ f h ∧ f h ≤ collar h) (C : ℝ) :
    Tendsto (fun h : ℝ => 2*exp (2*C*f h-√h)) atTop (𝓝 0) := by
  have he : Tendsto (fun h : ℝ => 2*C*f h - √h) atTop atBot := by
    apply tendsto_atBot_mono' _ _ (tendsto_sqrt_atTop.const_mul_atTop_of_neg
      (show (-1/2:ℝ) < 0 by norm_num))
    filter_upwards [radius_small (2*|C|), log_below_power (show (0:ℝ) < 1/2 by norm_num) 2]
      with h hr hl
    rw [← sqrt_eq_rpow] at hl
    have hh : 2*C*f h ≤ 2*|C| *(collar h:ℝ) :=
      mul_le_mul (by linarith [le_abs_self C]) (hf h).2 (hf h).1 (by positivity)
    linarith
  simpa only [Function.comp_def, mul_zero] using (tendsto_exp_atBot.comp he).const_mul 2

theorem junction_limit (C : ℝ) :
    Tendsto (fun h : ℝ => 2*exp (2*C*√(log (10+h))-√h)) atTop (𝓝 0) :=
  second_decay radius (fun _ => ⟨sqrt_nonneg _,Nat.le_ceil _⟩) C

end TwoD.J
