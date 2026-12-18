import LaneJ.Barriers
import LaneJ.Scales

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

open Real
set_option maxHeartbeats 1200000
variable {h r n : ℕ} {u v H : ℝ} {B : Op ι} {I : Type}


def winExponent (C : ℝ) := 2*C + 8
def winPay (C : ℝ) (k : ℕ) := exp (-(winExponent C)*(k:ℝ))
def guaranteed (C : ℝ) (k : ℕ) := exp (-(winExponent C+2*C)*(k:ℝ))
def slowRate (C : ℝ) (k : ℕ) := (guaranteed C k / (32*k))/1000
def fastRate : ℝ := (1/8)/1000

theorem guaranteed_le {C : ℝ} (hc : 0 ≤ C) (k : ℕ) : guaranteed C k ≤ 1 := by
  apply exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg (by unfold winExponent; linarith) (by positivity)

theorem slow_pos (C : ℝ) (k : ℕ) : 0 ≤ slowRate C k := by
  unfold slowRate guaranteed; positivity

theorem gate_small (C : ℝ) :
    ∀ᶠ h : ℕ in atTop, gate (slowRate C (collar h)) h (54*h) ≤ exp (-√h) := by
  have ht : Tendsto (fun x : ℝ => x^((1:ℝ)/6)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [hn.eventually (first_growth (winExponent C+2*C)),
    (ht.comp hn).eventually (eventually_ge_atTop 32000)] with h hh hp
  have hs : 32000*√(h:ℝ) ≤ (h:ℝ)^((2:ℝ)/3) := by
    rw [sqrt_eq_rpow, show (2:ℝ)/3=1/6+1/2 by norm_num,Real.rpow_add_of_nonneg
      (Nat.cast_nonneg _) (by norm_num) (by norm_num)]
    exact mul_le_mul_of_nonneg_right hp (by positivity)
  have he := hs.trans hh
  have eq : slowRate C (collar h)*(↑(54*h:ℕ) - 60*(h:ℝ)) =
      -(6/32000)*((h:ℝ)*exp (-(winExponent C+2*C)*(collar h:ℝ))/(collar h:ℝ)) := by
    unfold slowRate guaranteed
    push_cast
    ring
  rw [gate,exp_le_exp,eq]
  linarith [sqrt_nonneg (h:ℝ)]

theorem tiny_collar : ∀ᶠ h : ℕ in atTop, (collar h:ℝ) ≤ log h :=
  (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (by simpa using radius_small 1)

theorem discard_small :
    ∀ᶠ h : ℕ in atTop, discard fastRate (exp (collar h)) (67*h) h (54*h) ≤
      67*exp (-(1/8000)*(h:ℝ)) := by
  filter_upwards [tiny_collar, eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (log_below_power (show (0:ℝ)<1 by norm_num) 8000)] with h hk hh hl
  rw [rpow_one] at hl
  rw [discard,ite_eq_left (by omega : 54*h ≤ 60*h),raw]
  have hh' : 0 < (h:ℝ) := by positivity
  push_cast
  rw [mul_assoc 67, mul_assoc 67,mul_assoc (h:ℝ), ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  conv_lhs => lhs; rw [← exp_log hh']
  rw [← exp_add,exp_le_exp,fastRate]
  linarith

theorem late_weight {k : ℕ} (hk : 16 ≤ k) :
    2*exp (-(k:ℝ))*exp ((k:ℝ)/2) ≤ 1 ∧ 2*exp ((k:ℝ)/2) ≤ exp (k:ℝ) := by
  have ht : 16 ≤ (k:ℝ) := by exact_mod_cast hk
  have h1 : 2 ≤ exp ((k:ℝ)/2) := by linarith [add_one_le_exp ((k:ℝ)/2)]
  have h2 : 2*exp ((k:ℝ)/2) ≤ exp (k:ℝ) := by
    apply (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans_eq
    rw [← exp_add,add_halves]
  refine ⟨?_,h2⟩
  rw [exp_neg,mul_right_comm,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
  exact h2

end TwoD.J
