import LaneB.RadialGauge
import LaneB.RadialEcho
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {L h r k n : ℕ} {e : Sites (Torus L)} {a : Axes (Torus L)} {o : Torus L}
  {H : ℝ}


def radialCharge (H A : ℝ) :=
  8*(⌈H⌉₊:ℝ)^4 * momentCost (1/2) 0 *
    momentCost (1/2) (doubleSpeed ⌈H⌉₊ H H ⌈H⌉₊ (gramRate A)) *
    Real.exp (gramRate A) * 64

theorem radialCharge_nn (H A : ℝ) : 0 ≤ radialCharge H A := by
  unfold radialCharge
  have := momentCost_nn (1/2) 0
  have := momentCost_nn (1/2) (doubleSpeed ⌈H⌉₊ H H ⌈H⌉₊ (gramRate A))
  positivity

theorem radial_collar_sum (ha : Axial a o) {A : ℝ} (hA : 1 ≤ A)
    (hd : ∀ x, e.dim x ≤ ⌈H⌉₊) (r k : ℕ) :
    collarSum e (leftWeight a r k A) (leftRadius a r k) ⌈H⌉₊ H H ⌈H⌉₊ (gramRate A) ≤
      radialCharge H A * Real.exp (-(k:ℝ)) := by
  let U := momentCost (1/2) 0
  let V := momentCost (1/2) (doubleSpeed ⌈H⌉₊ H H ⌈H⌉₊ (gramRate A))
  have hU : 0 ≤ U := momentCost_nn _ _
  have hV : 0 ≤ V := momentCost_nn _ _
  let D := (⌈H⌉₊:ℝ)
  let C := 8 * D^4 * U * V
  have hC : 0 ≤ C := by unfold C; positivity
  unfold collarSum
  calc
    _ ≤ ∑ x, C * (Real.exp (gramRate A) * tailWeight a r k x) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have hx : (e.dim x:ℝ) ≤ D := Nat.cast_le.mpr (hd x)
      have hy : 0 ≤ leftWeight a r k A x := (left_nn x).1
      apply le_trans _ (mul_le_mul_of_nonneg_left (gram_site hA x) hC)
      apply le_trans (b := leftWeight a r k A x * (D^2 * (U *
        (commCost ⌈H⌉₊ H H ⌈H⌉₊ (gramRate A) (leftRadius a r k x) +
          commCost ⌈H⌉₊ H H ⌈H⌉₊ (gramRate A) (leftRadius a r k x)))))
      · have hn : 0 ≤ commCost ⌈H⌉₊ H H ⌈H⌉₊ (gramRate A) (leftRadius a r k x) := by
          unfold commCost
          exact mul_nonneg (by positivity) hV
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hx _) (mul_nonneg hU (add_nonneg hn hn))) hy
      · unfold C D U V commCost
        exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.mul_sum,← Finset.mul_sum]
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (tail_sum ha r k) (Real.exp_pos (gramRate A)).le) hC).trans_eq
      unfold C D U V radialCharge
      ring

def outerRate (H : ℝ) := 100000*(lens H + 1)

theorem outerRate_large (hH : 1 ≤ H) : 2 ≤ outerRate H := by unfold outerRate lens; linarith

theorem front_bounds {A : ℝ} (hA : 2 ≤ A) {x : Torus L}
    (hx : x ∈ sideCollar a r k false) :
    Real.exp ((A-1)*(k+a.d x:ℝ)) ≤ leftWeight a r k A x ∧
    leftWeight a r k A x ≤ Real.exp (300*A*(k+a.d x:ℝ)) := by
  obtain ⟨hh,hd,hu,_⟩ := collar_high hx
  have ha : 0 ≤ A := by linarith
  have hl : (k:ℝ)+a.d x ≤ radialGap a r k false x :=
    by exact_mod_cast (show k+a.d x ≤ radialGap a r k false x by omega)
  have ht : (radialGap a r k false x:ℝ) ≤ 300*(k+a.d x:ℝ) :=
    by exact_mod_cast (show radialGap a r k false x ≤ 300*(k+a.d x) by omega)
  rw [leftWeight,ite_eq_left hh,front_inside (by linarith) hh,Real.exp_le_exp,Real.exp_le_exp]
  constructor <;> linarith [mul_le_mul_of_nonneg_left hl ha,mul_le_mul_of_nonneg_left ht ha,
    Nat.cast_nonneg (α := ℝ) k,Nat.cast_nonneg (α := ℝ) (a.d x)]

theorem front_limit {A : ℝ} (hA : 2 ≤ A) {x y : Torus L}
    (hx : x ∈ sideCollar a r k false) (hy : y ∈ sideCollar a r k false)
    (h : leftWeight a r k A y ≤ leftWeight a r k A x) : k+a.d y ≤ 600*(k+a.d x) := by
  have he := Real.exp_le_exp.mp ((front_bounds hA hy).1.trans (h.trans (front_bounds hA hx).2))
  have h' : (k:ℝ)+a.d y ≤ 600*(k+a.d x:ℝ) := by
    apply le_of_mul_le_mul_left _ (show 0 < A by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hA (show 0 ≤ (k:ℝ)+a.d y by positivity)]
  exact_mod_cast h'

theorem front_price (hH : 1 ≤ H) (hk : 0 < k) {x : Torus L}
    (hx : x ∈ sideCollar a r k false) :
    (Real.exp (lens H)*Real.exp (lens H*↑(2*(1200*(k+a.d x)))))^8 ≤
      leftWeight a r k (outerRate H) x := by
  apply le_trans _ (front_bounds (outerRate_large hH) hx).1
  rw [← Real.exp_add,← Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  have h : 1 ≤ (k:ℝ)+a.d x := by exact_mod_cast (show 1 ≤ k+a.d x by omega)
  have hp : 0 ≤ lens H := by unfold lens; linarith
  unfold outerRate
  nlinarith [le_mul_of_one_le_right hp h]

end TwoD.B

