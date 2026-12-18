import LaneB.ExpSmall
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J

theorem width_lower (h : ℕ) :
    Real.log (10+(h:ℝ)) ≤ (junctionWidth h:ℝ)^2 := by
  have hl := Real.log_nonneg (show (1:ℝ) ≤ 10+h by linarith [Nat.cast_nonneg (α := ℝ) h])
  exact (Real.sq_sqrt hl).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil _) _)

theorem width_diverges : Tendsto junctionWidth atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (Real.exp ((b:ℝ)^2)))] with h hh
  have hx : Real.exp ((b:ℝ)^2) ≤ 10+(h:ℝ) :=
    hh.trans (le_add_of_nonneg_left (by norm_num))
  have ht := (Real.le_log_iff_exp_le (by positivity)).mpr hx
  exact Nat.cast_le (α := ℝ) |>.mp (le_of_sq_le_sq (ht.trans (width_lower h)) (by positivity))

theorem width_upper : ∀ᶠ h : ℕ in atTop, junctionWidth h ≤ h := by
  filter_upwards [eventually_ge_atTop (10:ℕ)] with h hh
  have hh' : (10:ℝ) ≤ h := by exact_mod_cast hh
  apply Nat.ceil_le.mpr
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  apply (Real.log_le_sub_one_of_pos (by positivity)).trans
  nlinarith

theorem cubic_dominates (C : ℝ) :
    ∀ᶠ h : ℕ in atTop, C*(h:ℝ)^2 ≤ (2:ℝ)^(junctionWidth h ^ 3) := by
  have hb := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have ht : Tendsto (fun h => Real.log 2*(junctionWidth h:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp width_diverges).const_mul_atTop hb
  filter_upwards [ht.eventually (eventually_ge_atTop (|C|+2)),
      width_diverges.eventually (eventually_ge_atTop 1)] with h hh hk
  let k := junctionWidth h
  have he : (h:ℝ) ≤ Real.exp ((k:ℝ)^2) :=
    (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 10)).trans
      ((Real.log_le_iff_le_exp (by positivity)).mp (width_lower h))
  have hu : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hv : 1 ≤ (k:ℝ)^2 := one_le_pow₀ hu
  have hC : C ≤ Real.exp |C| := by linarith [le_abs_self C,Real.add_one_le_exp |C|]
  apply le_trans (mul_le_mul hC (pow_le_pow_left₀ (by positivity) he 2)
    (sq_nonneg _) (Real.exp_pos _).le)
  change _ ≤ (2:ℝ)^(k^3)
  rw [pow_two (Real.exp _),← Real.exp_add,← Real.exp_add,
    ← Real.exp_log (by norm_num : (0:ℝ) < 2),← Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  change |C|+2 ≤ Real.log 2 * (k:ℝ) at hh
  linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (k:ℝ)),
    le_mul_of_one_le_right (abs_nonneg C) hv]

end TwoD.B

