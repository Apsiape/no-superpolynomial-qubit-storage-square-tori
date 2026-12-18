import LaneB.Decay
import LaneB.Averages
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J : ℝ}

def decayCost (y : ℝ) (d₀ : ℕ) (r J : ℝ) (z : ℕ) (q : ℝ) :=
  2 * (d₀ : ℝ)^2 * kernelCost y (speed (boxBounds 2 d₀ r J z 1) q r)

theorem decayCost_nn (y : ℝ) (d₀ : ℕ) (r J : ℝ) (z : ℕ) (q : ℝ) :
    0 ≤ decayCost y d₀ r J z q :=
  mul_nonneg (by positivity) (kernelCost_nn _ _)

theorem cut_tail {q y : ℝ} (hq : 0 ≤ q) (hy : |y| ≤ 1/2)
    {h : Interaction e} (hh : Sheet d₀ r J z h) {s : Finset (Torus L)} {V : Alg e}
    (hs : Supported e s V) (j : ℕ) :
    ‖cutIntegral y (energy h) V - truncate s j (cutIntegral y (energy h) V)‖ ≤
      decayCost y d₀ r J z q * s.card * ‖V‖ * Real.exp (-q*j) := by
  let P := ContinuousLinearMap.id ℂ (Alg e) - projectOnto e (ballOn s j)
  let C := 2*(d₀:ℝ)^2 * s.card * ‖V‖ * Real.exp (-q*j)
  let v := speed (boxBounds 2 d₀ r J z 1) q r
  have he (t : ℝ) : ‖P (evolve (energy h) V t)‖ ≤ C * Real.exp (v*|t|) := by
    rw [← turn_evolve (energy_hermitian h)]
    apply (locality_turn hq hh hs j t).trans_eq
    unfold C v
    rw [mul_assoc _ (Real.exp _),← Real.exp_add]
    congr 2; ring
  apply (cut_bound (energy_hermitian h) hy P (by unfold C; positivity) he).trans_eq
  unfold C v decayCost
  ring

def letterCost (y : ℝ) (d₀ : ℕ) (r J : ℝ) (z : ℕ) (q : ℝ) (m : ℕ) :=
  kernelCost y 0 + 2 * decayCost y d₀ r J z q * m * Real.exp q

theorem cut_shell {q y : ℝ} (hq : 0 ≤ q) (hy : |y| ≤ 1/2)
    {h : Interaction e} (hh : Sheet d₀ r J z h) {s : Finset (Torus L)} {V : Alg e}
    (hs : Supported e s V) {m : ℕ} (hm : s.card ≤ m) (j : ℕ) :
    ‖shell s (cutIntegral y (energy h) V) j‖ ≤
      letterCost y d₀ r J z q m * ‖V‖ * Real.exp (-q*j) := by
  have hd := decayCost_nn y d₀ r J z q
  have hk := kernelCost_nn y 0
  unfold letterCost
  cases j with
  | zero =>
    rw [shell,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
    apply (avg_norm _ _).trans
    apply (cut_norm (energy_hermitian h) hy _).trans
    rw [mul_comm]
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  | succ n =>
    apply (shell_bound s _ hq (cut_tail hq hy hh hs) n).trans
    rw [Nat.cast_succ,add_mul,add_mul]
    apply le_add_of_nonneg_of_le (by positivity)
    calc
      _ ≤ 2 * (decayCost y d₀ r J z q * m * ‖V‖) * Real.exp (-q*n) := by gcongr
      _ = _ := by
        rw [show -q*(n+1:ℝ) = -q*n + -q by ring,Real.exp_add,Real.exp_neg]
        field_simp

end TwoD.B
