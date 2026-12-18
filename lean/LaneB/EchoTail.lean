import LaneB.ShellTail
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J : ℝ} {τ : Type} [Fintype τ]

def rootBudget (s : τ → Finset (Torus L)) (V : τ → Alg e) (j : τ → ℕ) (g : ℝ) :=
  ∑ i, (s i).card * ‖V i‖ * Real.exp (-g*j i)

theorem rootBudget_nn (s : τ → Finset (Torus L)) (V : τ → Alg e) (j : τ → ℕ) (g : ℝ) :
    0 ≤ rootBudget s V j g := Finset.sum_nonneg fun _ _ => by positivity

def tailRate (d₀ : ℕ) (r J : ℝ) (z : ℕ) (B k g T : ℝ) :=
  8 * B * d₀^2 * Real.exp (k + realSpeed d₀ r J z (g+k+1)*|T|)

def trimmed (s : τ → Finset (Torus L)) (V : τ → Alg e)
    (j : τ → ℕ) (H : Alg e) (t : ℝ) :=
  ∑ i, truncate (s i) (j i) (evolve H (V i) t)

theorem abs_uIcc {T t : ℝ} (ht : t ∈ Set.uIcc 0 T) : |t| ≤ |T| := by
  rw [Set.mem_uIcc] at ht
  apply abs_le.mpr
  rcases ht with ht|ht <;> constructor <;> linarith [ht.1,ht.2,le_abs_self T,neg_le_abs T]

theorem evolved_sum {s : τ → Finset (Torus L)} {V : τ → Alg e} (j : τ → ℕ)
    (hs : ∀ i, (s i).Nonempty) (hv : ∀ i, Supported e (s i) (V i))
    {h : Interaction e} (hh : Sheet d₀ r J z h) {P : Super (Config e)} {B k g T t : ℝ}
    (hb : 0 ≤ B) (hk : 0 ≤ k) (hg : 0 ≤ g) (hp : ∀ i, OnBalls (s i) P B k) (ht : |t| ≤ |T|) :
    ‖P (evolve (energy h) (∑ i, V i) t - trimmed s V j (energy h) t)‖ ≤
      tailRate d₀ r J z B k g T * rootBudget s V j g := by
  have he : evolve (energy h) (∑ i, V i) t = ∑ i, evolve (energy h) (V i) t := by
    unfold evolve
    rw [Matrix.mul_sum, Matrix.sum_mul]
  rw [he,trimmed,← Finset.sum_sub_distrib,map_sum,rootBudget,Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  apply (evolved_tail (hs i) (hv i) hh hb hk hg (hp i) (j i) t).trans
  let v := realSpeed d₀ r J z (g+k+1)
  have hv' : 0 ≤ v := abs_nonneg _
  calc
    _ ≤ 8*B*d₀^2*(s i).card*‖V i‖ * Real.exp (k + v*|T|-g*j i) := by gcongr
    _ = _ := by
      rw [sub_eq_add_neg,Real.exp_add,tailRate,neg_mul]
      unfold v
      ring

def distortion (D : Op ι) : Super ι := similarity D - ContinuousLinearMap.id ℝ _

theorem distortion_apply (D X : Op ι) : distortion D X = similarity D X - X := rfl

theorem distortion_cost {D : Alg e} {s : Finset (Torus L)} {B k : ℝ}
    (hk : 0 ≤ k) (h : OnBalls s (similarity D) B k) : OnBalls s (distortion D) (B+1) k := by
  intro n X hx
  rw [distortion_apply,add_mul,add_mul,one_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h n X hx)
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))))

theorem exp_small {x : ℝ} (h : 0 ≤ x) (hx : x ≤ 1) :
    Real.exp x - 1 ≤ Real.exp 1 * x := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hx) h)
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [← Real.exp_add,add_neg_cancel,Real.exp_zero] at he
  linarith

end TwoD.B
