import LaneB.CoastEnergy
import LaneB.ExpOps
import LaneB.Families
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

variable {L h k n m d₀ z : ℕ} {e : Sites (Torus L)} {s : Finset (Torus L)}
  {r J β : ℝ} {F : Interaction e}
structure CoastParams where
  dim : ℕ
  range : ℝ
  size : ℝ
  degree : ℕ
  span : ℕ

variable (b : CoastParams)

def CoastParams.valid (F : Interaction e) := Sheet b.dim b.range b.size b.degree F
def CoastParams.mass := coastMass b.span b.degree b.range b.size
def CoastParams.loss := b.mass * kernelCost (1/2) 0
def CoastParams.rate := 4*b.loss + 4
def CoastParams.velocity := speed (boxBounds 2 b.dim b.range b.size b.degree 1) b.rate b.range
def CoastParams.delay := |b.velocity|+1
def CoastParams.time (k : ℕ) := (k:ℝ)/b.delay
def CoastParams.long := 4*b.loss*b.delay
def CoastParams.weight (k : ℕ) := Real.exp (b.loss*k)
def CoastParams.factor (y : ℝ) := decayCost y b.dim b.range b.size b.degree b.rate
def CoastParams.coeff := b.factor 0 + b.factor (1/2) + 2*(b.dim:ℝ)^2
def CoastParams.tail (k : ℕ) := b.coeff * coastArea b.span k * (b.mass*k) * Real.exp (-(b.rate-1)*k)
def CoastParams.load (k : ℕ) := 4*(b.weight k)^4 * b.tail k
def CoastParams.err (k : ℕ) := Real.exp 1 * b.load k

theorem CoastParams.mass_nn : 0 ≤ b.mass := coastMass_nn _ _ _ _
theorem CoastParams.loss_nn : 0 ≤ b.loss := mul_nonneg b.mass_nn (kernelCost_nn _ _)
theorem CoastParams.rate_nn : 0 ≤ b.rate := by unfold rate; linarith [b.loss_nn]
theorem CoastParams.delay_pos : 0 < b.delay := by unfold delay; positivity
theorem CoastParams.long_nn : 0 ≤ b.long := by
  unfold long; have := b.delay_pos; have := b.loss_nn; positivity
theorem CoastParams.time_nn (k : ℕ) : 0 ≤ b.time k := div_nonneg (by positivity) b.delay_pos.le
theorem CoastParams.time_eq (k : ℕ) : b.time k = b.delay⁻¹*k := div_eq_inv_mul _ _
theorem CoastParams.weight_ge (k : ℕ) : 1 ≤ b.weight k :=
  Real.one_le_exp (mul_nonneg b.loss_nn (Nat.cast_nonneg _))
theorem CoastParams.factor_nn (y : ℝ) : 0 ≤ b.factor y := decayCost_nn _ _ _ _ _ _
theorem CoastParams.coeff_nn : 0 ≤ b.coeff :=
  add_nonneg (add_nonneg (b.factor_nn _) (b.factor_nn _)) (by positivity)
theorem CoastParams.tail_nn (k : ℕ) : 0 ≤ b.tail k := by
  unfold tail; have := b.coeff_nn; have := b.mass_nn; positivity
theorem CoastParams.load_nn (k : ℕ) : 0 ≤ b.load k :=
  mul_nonneg (by positivity) (b.tail_nn _)
theorem CoastParams.err_nn (k : ℕ) : 0 ≤ b.err k := mul_nonneg (Real.exp_pos _).le (b.load_nn _)

theorem CoastParams.pays (k : ℕ) :
    2*b.tail k ≤ b.load k ∧ (b.weight k)^2*((b.weight k)^2*(2*b.tail k)) ≤ b.load k ∧
    ((b.weight k)^4+1)*(Real.exp 1 * b.tail k) ≤ b.err k := by
  have hh := one_le_pow₀ (b.weight_ge k) (n := 4)
  have ht := b.tail_nn k
  unfold CoastParams.err CoastParams.load
  refine ⟨mul_le_mul_of_nonneg_right (by linarith) ht,?_,?_⟩
  · rw [show (b.weight k)^2*((b.weight k)^2*(2*b.tail k)) = (2*(b.weight k)^4)*b.tail k by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) ht
  · rw [mul_left_comm _ (Real.exp 1)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) ht)
      (Real.exp_pos _).le

theorem CoastParams.load_small : ExpSmall b.load := by
  have he (k : ℕ) : b.load k =
      (4*b.coeff*(coastSide b.span:ℝ)^2*b.mass) * ((k:ℝ)^3 * Real.exp (-3*k)) := by
    unfold load weight tail coastArea rate
    push_cast
    rw [← Real.exp_nat_mul]
    simp only [mul_assoc]
    rw [mul_left_comm (Real.exp _) b.coeff,mul_left_comm (Real.exp _) ((_ * _)^2),
      mul_left_comm (Real.exp _) b.mass,mul_left_comm (Real.exp _) (k:ℝ),← Real.exp_add]
    ring_nf
  rw [show b.load = _ from funext he]
  exact (small_expRate (by norm_num : (0:ℝ)<3)).cube.scale _

theorem CoastParams.err_small : ExpSmall b.err := b.load_small.scale _

theorem CoastParams.far {t : ℝ} (ht : b.time k ≤ |t|) :
    (b.weight k)^4 ≤ Real.exp (b.long*(1+|t|)) := by
  rw [weight,← Real.exp_nat_mul,Real.exp_le_exp]
  have hd := b.delay_pos
  have he := (div_le_iff₀ hd).mp ht
  unfold long
  norm_num
  nlinarith only [mul_le_mul_of_nonneg_left (he.trans
    (show |t| * b.delay ≤ (1+|t|)*b.delay by nlinarith)) b.loss_nn]

end TwoD.B

