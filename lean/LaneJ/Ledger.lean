import LaneJ.Scales

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

open Real

theorem choose_D {c H C v R : ℝ} (hc : 0 < c) (hh : C < H) (hH : 0 < H) (hv : 0 < v) :
    ∃ D : ℝ, 1 < D ∧ R < c*D ∧ R+3 < H*D ∧ 2 < (H-C)*D ∧ 2 < v*D := by
  obtain ⟨D,hd⟩ := exists_gt (max 1 (max (R/c) (max ((R+3)/H) (max (2/(H-C)) (2/v)))))
  simp only [max_lt_iff,div_lt_iff₀ hc,div_lt_iff₀ hH,div_lt_iff₀ (sub_pos.mpr hh),
    div_lt_iff₀ hv] at hd
  exact ⟨D,hd.1,by rw [mul_comm]; exact hd.2.1,by rw [mul_comm]; exact hd.2.2.1,
    by rw [mul_comm]; exact hd.2.2.2.1,by rw [mul_comm]; exact hd.2.2.2.2⟩

theorem width_floor {D N : ℝ} (hd : 0 ≤ D) (hn : 1 ≤ N) :
    D*log N ≤ width D N := by
  exact (mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith : N ≤ 2*N))
    hd).trans (Nat.le_ceil _)

theorem lower_exp {D N c r : ℝ} (hd : 0 ≤ D) (hn : 1 ≤ N) (hc : 0 ≤ c) (hr : r ≤ c*D) :
    N^r ≤ exp (c*(width D N:ℝ)) := by
  rw [rpow_def_of_pos (by linarith : 0 < N),exp_le_exp]
  calc
    _ ≤ log N * (c*D) := mul_le_mul_of_nonneg_left hr (log_nonneg hn)
    _ = c * (D*log N) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (width_floor hd hn) hc

theorem small_exp {D N c r : ℝ} (hd : 0 ≤ D) (hn : 1 ≤ N) (hc : 0 ≤ c) (hr : r ≤ c*D) :
    exp (-c*(width D N:ℝ)) ≤ N^(-r) := by
  rw [neg_mul,exp_neg, rpow_neg (by linarith : 0 ≤ N)]
  exact (inv_le_inv₀ (exp_pos _) (Real.rpow_pos_of_pos (by linarith) _)).mpr (lower_exp hd hn hc hr)

theorem large_exp {D N C : ℝ} (hd : 0 ≤ D) (hn : 1 ≤ N) (hc : 0 ≤ C) :
    exp (C*(width D N:ℝ)) ≤ (exp C * 2^(C*D)) * N^(C*D) := by
  have hp : 0 < N := by linarith
  rw [mul_assoc,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le,Real.rpow_def_of_pos
    (by positivity),← exp_add,exp_le_exp]
  have hu : (width D N:ℝ) ≤ D*log (2*N)+1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hd (log_nonneg (by linarith)))).le
  nlinarith [mul_le_mul_of_nonneg_left hu hc]

theorem grid_room {D : ℝ} (hd : 0 < D) (A : ℝ) (ha : 0 ≤ A) :
    ∀ᶠ N in atTop, A*(width D N:ℝ) ≤ √N := by
  filter_upwards [eventually_ge_atTop (2:ℝ),log_below_power (show (0:ℝ)<1/2 by norm_num)
    (A*(2*D+1)), tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with N hn ht hl
  rw [← sqrt_eq_rpow] at ht
  have hu : (width D N:ℝ) ≤ D*log (2*N)+1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hd.le (log_nonneg (by linarith)))).le
  have he : log (2*N) ≤ log N + log N := by
    rw [← log_mul (by linarith : N ≠ 0) (by linarith)]
    exact log_le_log (by linarith) (by nlinarith)
  apply le_trans _ ht
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ha
  nlinarith

theorem short_ratio {N D H C : ℝ} (hn : 2 ≤ N) (hd : 0 ≤ D)
    (hh : C ≤ H) (hD : 2 ≤ (H-C)*D) :
    N * exp (-(H-C)*(width D N:ℝ)) ≤ 1/2 := by
  have hp : 0 < N := by linarith
  apply (mul_le_mul_of_nonneg_left (small_exp hd (by linarith : 1 ≤ N)
    (sub_nonneg.mpr hh) hD) hp.le).trans
  rw [rpow_neg hp.le,Real.rpow_two,← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  nlinarith

theorem short_geom {x : ℝ} (hx : 0 ≤ x) (hs : x ≤ 1/2) :
    Summable (fun s : ℕ => x^s) ∧ (∑' s : ℕ, x^s) ≤ 2 := by
  have h := hasSum_geometric_of_lt_one hx (show x < 1 by linarith)
  refine ⟨h.summable,?_⟩
  rw [h.tsum_eq, inv_le_iff_one_le_mul₀ (by linarith)]
  linarith

theorem long_decay {D c v : ℝ} (hd : 0 ≤ D) (hc : 0 < c) (hv : 0 < v)
    (hD : 2 ≤ v*D) (C R : ℝ) (hr : 0 ≤ R) :
    ∀ᶠ N in atTop, exp (C*N-c*exp (v*(width D N:ℝ))) ≤ N^(-R) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((C+R)/c)] with N hn ht
  have hp : 0 < N := by linarith
  have hw := lower_exp hd hn hv.le hD
  rw [Real.rpow_two] at hw
  rw [Real.rpow_def_of_pos hp,exp_le_exp]
  have h := (div_le_iff₀ hc).mp ht
  nlinarith only [mul_le_mul_of_nonneg_right h hp.le,mul_le_mul_of_nonneg_left hw hc.le,
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) hr,hr]

end TwoD.J
