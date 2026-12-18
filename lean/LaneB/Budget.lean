import LaneB.EchoScale
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J : ℝ} {τ : Type} [Fintype τ]

def rootMass (s : τ → Finset (Torus L)) (V : τ → Alg e) (i : τ) := (s i).card * ‖V i‖

def echoCost (d₀ : ℕ) (B k C : ℝ) := 16 * B * d₀^2 * Real.exp k * C

theorem binned_budget {s : τ → Finset (Torus L)} {V : τ → Alg e}
    {b j : τ → ℕ} {C H g : ℝ} (hc : 0 ≤ C) (hm : BinBound b (rootMass s V) C)
    (hj : ∀ i, V i ≠ 0 → H + b i ≤ g*j i) :
    rootBudget s V j g ≤ 2*C*Real.exp (-H) := by
  have h := bin_sum hc hm (fun n => Real.exp (-1*(n:ℝ))) (fun n => (Real.exp_pos _).le)
    (exp_tail_sum (q := 1) le_rfl)
  apply le_trans _ (mul_le_mul_of_nonneg_right h (Real.exp_pos (-H)).le)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases he : V i = 0
  · simp [rootMass,he]
  unfold rootMass
  rw [mul_comm (Real.exp _),mul_assoc _ (Real.exp _) (Real.exp _),← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.exp_le_exp.mpr (by linarith [hj i he])

theorem budget_rate {s : τ → Finset (Torus L)} {V : τ → Alg e}
    {b j : τ → ℕ} {C H g B k E t : ℝ} (hc : 0 ≤ C) (hm : BinBound b (rootMass s V) C)
    (hj : ∀ i, V i ≠ 0 → H + b i ≤ g*j i) (hb : 0 ≤ B)
    (ht : realSpeed d₀ r J z (g+k+1)*|t| - H ≤ E) :
    tailRate d₀ r J z B k g t * rootBudget s V j g ≤ echoCost d₀ B k C * Real.exp E := by
  apply (mul_le_mul_of_nonneg_left (binned_budget hc hm hj)
    (by unfold tailRate; positivity : 0 ≤ tailRate d₀ r J z B k g t)).trans
  unfold tailRate echoCost
  rw [Real.exp_add]
  calc
    _ = 16 * B * d₀^2 * Real.exp k * C *
      Real.exp (realSpeed d₀ r J z (g+k+1)*|t| - H) := by
        rw [sub_eq_add_neg,Real.exp_add];ring
    _ ≤ _ := by gcongr

theorem budget_nn (d₀ : ℕ) {B k C : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C) :
    0 ≤ echoCost d₀ B k C := by unfold echoCost; positivity

theorem rate_start {v w t : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w) (ht : |t| ≤ w / (2*(v+1))) :
    v*|t|-w ≤ -(w/2) := by
  have h := (le_div_iff₀ (by positivity : 0 < 2*(v+1))).mp ht
  nlinarith [abs_nonneg t]

theorem rate_small {C w t : ℝ} (hc : 0 ≤ C) (ht : |t| ≤ w) (hw : 8*C ≤ w) :
    C*Real.exp (-(w/2))*|t| ≤ 1 := by
  by_cases he : w = 0
  · rw [show C = 0 by linarith];simp
  rw [Real.exp_neg,mul_right_comm,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
  have hw' : 0 < w := lt_of_le_of_ne (by linarith) (Ne.symm he)
  have h := Real.sum_le_exp_of_nonneg (x := w/2) (by positivity) 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  nlinarith [mul_le_mul_of_nonneg_left ht hc,mul_le_mul_of_nonneg_right hw hw'.le]


end TwoD.B
