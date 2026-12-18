import LaneJ.Scales

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

open Real
set_option maxHeartbeats 900000
variable {k m i : ℕ} {x y u z₀ : ℝ}

def tailMass (x : ℝ) (m i : ℕ) := if i = m then x^i else x^i*(1-x)

theorem weighted_tail (x y : ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (m+1), tailMass x m i * y^i =
    (∑ i ∈ Finset.range m, (x*y)^i*(1-x)) + (x*y)^m := by
  rw [Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [tailMass,ite_eq_right (Finset.mem_range.mp hi).ne,mul_pow]; ring
  · rw [tailMass,ite_eq_left rfl,mul_pow]

theorem total_tail (x : ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (m+1), tailMass x m i = 1 := by
  have he := weighted_tail x 1 m
  simp only [one_pow,mul_one] at he
  rw [he,← Finset.sum_mul,show 1-x = -(x-1) by ring,mul_neg,geom_sum_mul]
  ring

theorem tail_upper (hx : 0 ≤ x) (hy : 1 ≤ y) (hs : x*y < 1) (m : ℕ) :
    ∑ i ∈ Finset.range (m+1), tailMass x m i * y^i ≤ (1-x)/(1-x*y) := by
  rw [weighted_tail,le_div_iff₀ (by linarith),← Finset.sum_mul,add_mul,
    mul_right_comm, show 1-x*y = -(x*y-1) by ring,mul_neg,geom_sum_mul]
  have hh : 0 ≤ (x*y)^m := pow_nonneg (mul_nonneg hx (zero_le_one.trans hy)) _
  nlinarith only [mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hx hy) hh]

def prob (m i : ℕ) := tailMass (exp (-2)) m i

theorem exp_small (hu : 0 ≤ u) (hu' : u ≤ 1/2) : exp u ≤ 1+2*u := by
  have h : 1-u ≤ exp (-u) := by linarith [add_one_le_exp (-u)]
  have h' := mul_le_mul_of_nonneg_left h (exp_pos u).le
  rw [← exp_add,add_neg_cancel,exp_zero] at h'
  nlinarith [mul_nonneg hu (show 0 ≤ 1/2-u by linarith)]

theorem prob_lower (m i : ℕ) : (1/2)*exp (-2*(i:ℝ)) ≤ prob m i := by
  have hs : exp (-2) ≤ 1/3 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 2])
  rw [mul_comm (-2) _,Real.exp_nat_mul,prob,tailMass]
  have hp : 0 ≤ exp (-2)^i := by positivity
  split <;> nlinarith

theorem prob_pos (m i : ℕ) : 0 < prob m i :=
  lt_of_lt_of_le (by positivity) (prob_lower m i)

theorem prob_total (m : ℕ) : ∑ i ∈ Finset.range (m+1), prob m i = 1 :=
  total_tail _ _

theorem prob_upper (hu : 0 ≤ u) (hu' : u ≤ 1/8) (m : ℕ) :
    ∑ i ∈ Finset.range (m+1), prob m i * (exp u)^i ≤ 1+2*u := by
  have hs : exp (-2) ≤ 1/3 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 2])
  have he := exp_small hu (by linarith)
  have hx := exp_pos (-2)
  have hq : exp (-2)*exp u ≤ 1/2 := by nlinarith
  apply (tail_upper hx.le (one_le_exp_iff.mpr hu) (show exp (-2)*exp u < 1 by linarith) m).trans
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left he hx.le]

def stride (k i : ℕ) := 1000*(k+(k+i)+1)

theorem weighted_prob (hu : 0 ≤ u) (hu' : u ≤ 1/8) (hk : 1 ≤ k) (m : ℕ) :
    ∑ i ∈ Finset.range (m+1), prob m i * exp ((u/1000)*(stride k i:ℝ)) ≤
      exp (3*u*(k:ℝ))*(1+2*u) := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  apply le_trans _ (mul_le_mul_of_nonneg_left (prob_upper hu hu' m) (exp_pos _).le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm (exp _) (prob _ _),← Real.exp_nat_mul,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (prob_pos ..).le
  rw [Real.exp_le_exp,stride]
  push_cast
  nlinarith

theorem early_moment (hk : 1 ≤ k) (hp : 0 < z₀) (hp' : z₀ ≤ 1)
    (hu : u = z₀/(32*k)) (m : ℕ) :
    2 * (∑ i ∈ Finset.range (m+1), prob m i * (exp ((u/1000)*(stride k i:ℝ))-1)) ≤ z₀ := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk0 : 0 < (k:ℝ) := by linarith
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have he : z₀ = 32*u*k := by rw [hu]; field_simp
  have hu' : u ≤ 1/8 := by nlinarith
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,prob_total]
  have hq := weighted_prob hu0 hu' hk m
  have h1 := exp_small (show 0 ≤ 3*u*(k:ℝ) by positivity) (by linarith)
  have h2 := hq.trans (mul_le_mul_of_nonneg_right h1 (by positivity))
  nlinarith only [he,h2,mul_le_mul_of_nonneg_right hu' (show 0 ≤ u*k by positivity),
    le_mul_of_one_le_right hu0 hk']

theorem late_moment (hk : 16 ≤ k) (m : ℕ) :
    ∑ i ∈ Finset.range (m+1), prob m i * exp (((1/8)/1000)*(stride k i:ℝ)) ≤
      exp ((k:ℝ)/2) := by
  have hk' : 16 ≤ (k:ℝ) := by exact_mod_cast hk
  apply (weighted_prob (by norm_num) (by norm_num) (show 1 ≤ k by omega) m).trans
  calc
    _ ≤ exp (3*(1/8)*(k:ℝ))*exp ((k:ℝ)/8) :=
      mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp ((k:ℝ)/8)]) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

end TwoD.J
