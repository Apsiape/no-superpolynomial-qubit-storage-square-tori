import Foundation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem simplex_bound {a b C : ℝ} {n : ℕ} (f : ℝ → E)
    (h : ∀ t ∈ uIcc a b, ‖f t‖ ≤ C * |t-a|^n) :
    ‖∫ t : ℝ in a..b, f t‖ ≤ C * (|b-a|^(n+1)/(n+1)) := by
  have hi : IntervalIntegrable (fun t : ℝ => C * |t-a|^n) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.norm_integral_eq_norm_integral_uIoc]
  refine (norm_integral_le_of_norm_le hi.def' ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    exact h t (uIoc_subset_uIcc ht)
  · rw [integral_const_mul,integral_pow_abs_sub_uIoc]

def iterInt (M : ℝ → E →L[ℝ] E) (x : E) : ℕ → ℝ → E
  | 0 => fun _ => x
  | n+1 => fun t => ∫ s in (0:ℝ)..t, M s (iterInt M x n s)

theorem iter_cont {M : ℝ → E →L[ℝ] E} (hm : Continuous M) (x : E) (n : ℕ) :
    Continuous (iterInt M x n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    rw [iterInt]
    exact (intervalIntegral.differentiable_integral_of_continuous (hm.clm_apply ih)).continuous

theorem iter_deriv {M : ℝ → E →L[ℝ] E} (hm : Continuous M) (x : E) (n : ℕ) (t : ℝ) :
    HasDerivAt (iterInt M x (n+1)) (M t (iterInt M x n t)) t := by
  have hc := hm.clm_apply (iter_cont hm x n)
  rw [iterInt]
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem iter_bound (M : ℝ → E →L[ℝ] E) (x : E) (n : ℕ) (t : ℝ) {C : ℝ}
    (hc : 0 ≤ C) (h : ∀ s ∈ uIcc 0 t, ∀ y, ‖M s y‖ ≤ C * ‖y‖) :
    ‖iterInt M x n t‖ ≤ ‖x‖ * ((C*|t|)^n / (n.factorial:ℝ)) := by
  induction n generalizing t with
  | zero => simp [iterInt]
  | succ n ih =>
    rw [iterInt]
    apply le_trans (simplex_bound (n := n) (C := C * ‖x‖ * C^n / n.factorial) _ ?_)
    · rw [sub_zero, Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ, mul_pow,pow_succ C]
      apply le_of_eq
      field_simp
    · intro s hs
      apply (h s hs _).trans
      apply (mul_le_mul_of_nonneg_left
        (ih s (fun r hr => h r (uIcc_subset_uIcc_left hs hr))) hc).trans_eq
      rw [sub_zero,mul_pow]
      ring

theorem iter_majorant (M : ℝ → E →L[ℝ] E) (x : E) (n : ℕ) {R C : ℝ}
    (hc : 0 ≤ C) (h : ∀ s ∈ Icc (-R) R, ‖M s‖ ≤ C)
    {t : ℝ} (ht : |t| ≤ R) :
    ‖iterInt M x n t‖ ≤ ‖x‖ * ((C*R)^n / (n.factorial:ℝ)) := by
  have hr := (abs_nonneg _).trans ht
  refine (iter_bound M x n t hc ?_).trans (by gcongr)
  intro s hs y
  have he : s ∈ Icc (-R) R := by
    rw [mem_uIcc] at hs
    rw [abs_le] at ht
    rcases hs with hs|hs <;> constructor <;> linarith [hs.1,hs.2]
  exact (M s).le_of_opNorm_le (h s he) y

theorem exp_sum (v : ℝ) : HasSum (fun n : ℕ => v^n / (n.factorial:ℝ)) (Real.exp v) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp v

theorem iter_summable {M : ℝ → E →L[ℝ] E} (hm : Continuous M) (x : E) (t : ℝ) :
    Summable fun n => iterInt M x n t := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hm.continuousOn (s := Icc (-|t|) |t|))
  have hc := (norm_nonneg _).trans (hC t (abs_le.mp le_rfl))
  exact Summable.of_norm_bounded ((exp_sum (C*|t|)).summable.mul_left ‖x‖)
    (fun n => iter_majorant M x n hc hC le_rfl)

def propagator (M : ℝ → E →L[ℝ] E) (x : E) (t : ℝ) := ∑' n, iterInt M x n t

theorem prop_zero (M : ℝ → E →L[ℝ] E) (x : E) : propagator M x 0 = x := by
  rw [propagator, tsum_eq_single 0,iterInt]
  intro n hn
  cases n with
  | zero => exact (hn rfl).elim
  | succ n => simp [iterInt]

theorem prop_bound (M : ℝ → E →L[ℝ] E) (x : E) (t : ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ s ∈ uIcc 0 t, ∀ y, ‖M s y‖ ≤ C * ‖y‖) :
    ‖propagator M x t‖ ≤ ‖x‖ * Real.exp (C*|t|) := by
  have hs := ((exp_sum (C*|t|)).summable.mul_left ‖x‖)
  have he := fun n => iter_bound M x n t hc h
  have hn := Summable.of_nonneg_of_le (fun n => norm_nonneg _) he hs
  refine (norm_tsum_le_tsum_norm hn).trans ((hn.tsum_le_tsum he hs).trans_eq ?_)
  exact ((exp_sum (C*|t|)).mul_left ‖x‖).tsum_eq

theorem prop_deriv {M : ℝ → E →L[ℝ] E} (hm : Continuous M) (x : E) (t : ℝ) :
    HasDerivAt (propagator M x) (M t (propagator M x t)) t := by
  let R := |t| + 1
  have ht : t ∈ Ioo (-R) R := abs_lt.mp (by dsimp [R]; linarith)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hm.continuousOn (s := Icc (-R) R))
  have hc := (norm_nonneg _).trans (hC t (Ioo_subset_Icc_self ht))
  have hD := hasDerivAt_tsum_of_isPreconnected
    (((exp_sum (C*R)).summable.mul_left ‖x‖).mul_left C)
    isOpen_Ioo isPreconnected_Ioo (g := fun n => iterInt M x (n+1))
    (g' := fun n u => M u (iterInt M x n u))
    (fun n u _ => iter_deriv hm x n u)
    (fun n u hu => ((M u).le_of_opNorm_le (hC u (Ioo_subset_Icc_self hu)) _).trans
      (mul_le_mul_of_nonneg_left (iter_majorant M x n hc hC (abs_lt.mpr hu).le) hc))
    ht ((summable_nat_add_iff 1).mpr (iter_summable hm x t)) ht
  have he : propagator M x = fun u => x + ∑' n, iterInt M x (n+1) u := by
    funext u
    exact (iter_summable hm x u).tsum_eq_zero_add
  have hd := hD.const_add x
  rw [← he] at hd
  have hq : M t (propagator M x t) = ∑' n, M t (iterInt M x n t) :=
    (M t).map_tsum (iter_summable hm x t)
  rw [hq]
  exact hd


theorem prop_deviation (M : ℝ → E →L[ℝ] E) (x : E) (t : ℝ) {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ s ∈ uIcc 0 t, ∀ y, ‖M s y‖ ≤ C * ‖y‖) :
    ‖propagator M x t - x‖ ≤ ‖x‖ * (Real.exp (C*|t|)-1) := by
  have hs := ((exp_sum (C*|t|)).summable.mul_left ‖x‖)
  have he := fun n => iter_bound M x n t hc h
  have hn := Summable.of_nonneg_of_le (fun n => norm_nonneg _) he hs
  rw [propagator,hn.of_norm.tsum_eq_zero_add,iterInt,add_sub_cancel_left]
  have h1 := (summable_nat_add_iff 1).mpr hn
  have h2 := (summable_nat_add_iff 1).mpr hs
  refine (norm_tsum_le_tsum_norm h1).trans ((h1.tsum_le_tsum (fun n => he (n+1)) h2).trans_eq ?_)
  have hh := ((exp_sum (C*|t|)).mul_left ‖x‖).tsum_eq
  rw [hs.tsum_eq_zero_add] at hh
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one] at hh
  linear_combination hh

theorem dyson (n u : ℕ) :
    ((n+u).choose n : ℝ) / ((n+u).factorial : ℝ) = 1 / ((n.factorial : ℝ)*u.factorial) := by
  rw [div_eq_div_iff (by positivity) (by positivity),one_mul,← mul_assoc]
  have he := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n u)
  rw [Nat.add_sub_cancel_left] at he
  exact_mod_cast he

end TwoD.B
