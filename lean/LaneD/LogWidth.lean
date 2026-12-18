import LaneD.TimeSplit
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.B TwoD.X
open TwoD.J (Mesh vertex volume)
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z : ℕ} {r J β C q y : ℝ}

open Real
open TwoD.J (width log_below_power width_top grid_room lower_exp)

theorem width_range {D : ℝ} (hD : 80000 ≤ D) :
    ∀ᶠ N : ℝ in atTop, 1 ≤ N ∧ 1 ≤ (width D N:ℝ) ∧ N ≤ exp (width D N) ∧
      (width D N:ℝ) ≤ (2*D+1)*log N ∧ exp (-N) ≤ N^(-9:ℝ) := by
  have hd : 0 < D := by linarith
  filter_upwards [eventually_ge_atTop (2:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (width_top hd).eventually (eventually_ge_atTop 1),log_below_power one_pos 9] with N hn hl hh hs
  change 2 ≤ N at hn
  change 1 ≤ log N at hl
  have h1 : 1 ≤ N := by linarith only [hn]
  refine ⟨h1,by exact_mod_cast hh,?_,?_,?_⟩
  · simpa only [one_mul,rpow_one] using lower_exp hd.le h1 zero_le_one
      (by linarith only [hD] : (1:ℝ) ≤ 1*D)
  · have hu : (width D N:ℝ) ≤ D*log (2*N)+1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hd.le (log_nonneg (by linarith only [hn])))).le
    have he : log (2*N) ≤ log N + log N := by
      rw [← log_mul (by linarith only [hn] : N ≠ 0) (by linarith only [hn])]
      exact log_le_log (by linarith only [hn]) (mul_le_mul_of_nonneg_right hn (by linarith only [hn]))
    nlinarith only [hu,he,hl,hd]
  · rw [rpow_def_of_pos (by linarith only [hn] : 0 < N),exp_le_exp]
    rw [rpow_one] at hs
    linarith only [hs]

theorem width_room {k : ℕ} {D : ℝ} (hD : 0 < D) :
    ∀ᶠ N : ℕ in atTop, ∀ {L : ℕ}, N = L^2 → k*width D N ≤ L := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (grid_room hD k (by positivity))]
    with N hN
  rintro L rfl
  rw [show ((L^2 : ℕ) : ℝ) = (L:ℝ)^2 by push_cast; rfl,Real.sqrt_sq (by positivity)] at hN
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_mul,Nat.cast_pow]
  exact hN

def Branches (N : ℕ) (P : Propagator ι) (T ε : ℝ) :=
  ∀ a v : ℝ, 0 ≤ a → T/N ≤ v-a → BranchInterval N ε P a v

end TwoD.D
