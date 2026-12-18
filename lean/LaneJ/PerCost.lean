import LaneJ.Inputs
import LaneJ.Polynomial

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {L n h : ℕ} {g : Mesh L n h} {hn : 100 ∣ n} {d : Sites (Torus L)}
set_option maxHeartbeats 800000

open Real

theorem per_power {N R : ℝ} (hn : 1 ≤ N) :
    N^(-(R+3)) = N^(-R) / N^3 := by
  have ha : 0 < N := by linarith
  rw [show -(R+3) = -R - 3 by ring, Real.rpow_sub ha, show (3:ℝ) = ↑(3:ℕ) by norm_num, Real.rpow_natCast]

theorem per_bound (t : PerRates) {N D R : ℝ} (hn : 2 ≤ N) (hg : 3*t.A ≤ N)
    (hd : 0 ≤ D) (hh : R+3 ≤ t.H*D) (hr : 2 ≤ (t.H-t.A)*D)
    (hl : exp (t.A*N-t.c*exp (t.v*(width D N:ℝ))) ≤ N^(-(R+3))) :
    perCost t N (width D N) ≤ N^(-R) := by
  have ht := t.apos
  have h0 := t.faster
  have hp : 0 < N := by linarith
  have he := small_exp hd (show 1 ≤ N by linarith) (by linarith : 0 ≤ t.H) hh
  have hq : seriesRatio t N (width D N) ≤ 1/2 :=
    short_ratio hn hd (by linarith) hr
  have hs := (short_geom (by unfold seriesRatio; positivity) hq).2
  have h1 : 1 ≤ N := by linarith
  calc
    _ ≤ t.A*N*N^(-(R+3))*2 + t.A*N*N^(-(R+3)) := by
      unfold perCost
      gcongr
      exact tsum_nonneg (fun _ => by unfold seriesRatio; positivity)
    _ = (3*t.A*N) * (N^(-R)/N^3) := by rw [per_power h1]; ring
    _ ≤ N^3 * (N^(-R)/N^3) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply (mul_le_mul_of_nonneg_right hg hp.le).trans
      rw [← pow_two]
      exact pow_le_pow_right₀ h1 (by norm_num)
    _ = _ := by field_simp

theorem per_half {N R : ℝ} (hn : 2 ≤ N) (hr : 1 ≤ R) : N^(-R) ≤ 1/2 := by
  rw [Real.rpow_neg (by linarith : 0 ≤ N),← one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (hn.trans (Real.self_le_rpow_of_one_le (by linarith) hr))

theorem vol_top : Tendsto volume atTop atTop := by
  apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
  intro x
  unfold volume
  exact_mod_cast (show x ≤ x^2 from by nlinarith)

theorem vol_sqrt (L : ℕ) : √(volume L) = L := by
  rw [volume,Nat.cast_pow,Real.sqrt_sq (by positivity)]

structure Ready (t : PerRates) (D N R : ℝ) : Prop where
  large : 2 ≤ N
  half : N^(-R) ≤ 1/2
  series : seriesRatio t N (width D N) ≤ 1/2
  total : perCost t N (width D N) ≤ N^(-R)

theorem ready_late (t : PerRates) {D R : ℝ} (hd : 0 < D) (hR : 1 ≤ R)
    (hh : R+3 ≤ t.H*D) (hr : 2 ≤ (t.H-t.A)*D) (hv : 2 ≤ t.v*D) :
    ∀ᶠ N in atTop, Ready t D N R := by
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (3*t.A),
    long_decay hd.le t.cpos t.vpos hv t.A (R+3) (by linarith)] with N hn hg hl
  exact ⟨hn,per_half hn hR,short_ratio hn hd.le (by linarith [t.faster]) hr,
    per_bound t hn hg hd.le hh hr hl⟩

theorem pass_cut {t : PerRates} {D R C : ℝ} {f : Frame d n} {W : Alg d}
    (q : Ready t D (volume L) R) (hp : Perimeter t (width D (volume L)) f)
    (hx : Exterior g W f C) :
    TraceTests f.ω (rotate f.basis W * (rotate f.basis W)ᴴ) (C*(volume L)^(-R)) :=
  hx.estimate _ ((hp.2 q.series (q.total.trans (q.half.trans (by norm_num)))).trans q.total) q.half

end TwoD.J
