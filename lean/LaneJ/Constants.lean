import LaneJ.Radius
import LaneJ.GenCost

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {S : Type} [Fintype S] [DecidableEq S] {a : Axes S} {d : Sites S}
variable {h r k i s j : ℕ} {e : Track} {w : Removal} {X Y : Alg d}
variable {A B C M N t : ℝ} {D : Drive d}
open Real
set_option maxHeartbeats 1700000

def growth (M : ℝ) := 2800040 + 3*M

theorem large_rate (ha : 0 ≤ A) (hb : 1 ≤ B) :
    1 ≤ rateCost A B := by
  have h₁ := one_le_exp_iff.mpr ha
  rw [rateCost]
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) h₁) hb

theorem add_exp {u v : ℝ} (hx : A ≤ exp u) (hy : B ≤ exp u) (h : u+1 ≤ v) :
    A+B ≤ exp v := by
  have he : 2 ≤ exp 1 := by linarith [add_one_le_exp 1]
  apply le_trans _ (exp_le_exp.mpr h)
  rw [exp_add]
  nlinarith [exp_pos u]

theorem expand_le {u v : ℝ} (hx : u ≤ v) : exp u ≤ exp v := exp_le_exp.mpr hx

theorem exp_upper16 : (16:ℝ) ≤ exp 16 := by linarith [add_one_le_exp 16]

theorem full_growth (hm : 1 ≤ M) (hk : 1 ≤ (k:ℝ)) :
    solutionFee (M*k) (exp (2800000*k)*(M*k)) ≤ exp (growth M*k) := by
  have hp : 0 ≤ M*k := mul_nonneg (by linarith) (by positivity)
  have he : M*k ≤ exp (M*k) := by linarith [add_one_le_exp (M*k)]
  rw [solutionFee,extra]
  apply add_exp (u := 28+2800000*k+3*(M*k))
  · apply exp_le_exp.mpr; linarith
  · calc
      _ = 16*exp 12*exp (2800000*k)*(M*k)*exp (2*(M*k)) := by ring
      _ ≤ exp 16*exp 12*exp (2800000*k)*exp (M*k)*exp (2*(M*k)) := by
        gcongr; exact exp_upper16
      _ = _ := by simp only [← exp_add]; congr 1; ring
  · rw [growth]; nlinarith

theorem twice_exp (hk : M ≤ (k:ℝ)) :
    exp (-100*k)*(M*k) ≤ exp (-98*k) := by
  have he : (k:ℝ) ≤ exp k := by linarith [add_one_le_exp k]
  calc
    _ ≤ exp (-100*k)*(exp k*exp k) := by gcongr; exact hk.trans he
    _ = _ := by rw [← exp_add,← exp_add]; congr 1; ring

theorem fast_growth (hk : 1 ≤ (k:ℝ)) :
    rapidFee (exp (-98*k)) ≤ exp (-50*k) := by
  rw [rapidFee,extra]
  apply add_exp (u := 30-98*k)
  · rw [← exp_add,exp_le_exp]; linarith
  · calc
      _ = 16*exp 12*exp (-98*k)*exp (2*1) := by ring
      _ ≤ exp 16*exp 12*exp (-98*k)*exp (2*1) := by gcongr; exact exp_upper16
      _ = _ := by simp only [← exp_add]; congr 1; ring
  · linarith

theorem early_budget (h₀ : RangeOK h r k) (ha : 0 ≤ A) (hb : 1 ≤ B)
    (hf : CutFlow a h r k w A B X D) (hs : Support a h r k A D) :
    OdeBudget a r (pathH D) (rateCost A B*k) (exp (2800000*k)*(rateCost A B*k)) := by
  have hm := large_rate ha hb
  have hm₀ : 0 ≤ rateCost A B := by linarith
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by have := h₀.large; omega)
  refine ⟨one_le_mul_of_one_le_of_one_le hm hk,by positivity,?_,?_⟩
  · intro t ht
    have hx := rate_sum h₀ hf hs (by linarith) ht (q := 0) (by norm_num) le_rfl
    apply (expanded_norm le_rfl hx).trans
    have he : exp (radiusFee w k 0) ≤ 1 := by
      rw [exp_le_one_iff,radiusFee]
      split <;> linarith
    exact mul_le_of_le_one_left (by positivity) he
  · intro t ht
    refine (rate_sum h₀ hf hs (by linarith) ht le_rfl (by norm_num)).relax ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [exp_le_exp,radiusFee]; split <;> linarith

theorem late_budget (h₀ : RangeOK h r k) (hb : 1 ≤ B) (hk : rateCost A B ≤ k)
    (hf : CutFlow a h r k w A B X D) (hs : Support a h r k A D) (hw : steep w = true) :
    OdeBudget a r (pathH D) 1 (exp (-98*k)) := by
  have he (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      Expanded d (fourBalls a r) 14 (pathH D t) (exp (-98*k)) := by
    apply (rate_sum h₀ hf hs (by linarith) ht le_rfl (by norm_num)).relax
    rw [radiusFee,ite_eq_left hw]
    exact twice_exp hk
  refine ⟨le_rfl,(exp_pos _).le,fun t ht => (expanded_norm (by norm_num) (he t ht)).trans ?_,he⟩
  rw [exp_le_one_iff]
  linarith [Nat.cast_nonneg (α := ℝ) k]

end TwoD.J
