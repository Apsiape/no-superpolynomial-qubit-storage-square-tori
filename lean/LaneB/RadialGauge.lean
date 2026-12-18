import LaneB.CutRows
import LaneB.BandDrivers
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
set_option linter.unusedSectionVars false
open TwoD.J
variable {S : Type} [Fintype S] [DecidableEq S]
variable {L h r k n : ℕ} {e : Sites (Torus L)} {a : Axes (Torus L)} {o : Torus L}
  {H : ℝ}


def frontWeight (a : Axes S) (r k : ℕ) (A : ℝ) (x : S) :=
  Real.exp (A*(300*(a.R x:ℝ) - (300*r+(100*k+a.d x))) - k - a.d x)

def leftWeight (a : Axes S) (r k : ℕ) (A : ℝ) (x : S) :=
  if highEdge a r k x then frontWeight a r k A x else 0

def leftRadius (a : Axes S) (r k : ℕ) (x : S) :=
  (radialGap a r k false x - 1)/301

def tailWeight (a : Axes S) (r k : ℕ) (x : S) :=
  Real.exp (-(k:ℝ)) * (Real.exp (-1*(a.d x:ℝ)) * Real.exp (-1*(radialGap a r k false x:ℝ)))

theorem left_nn (x : S) {a : Axes S} {A : ℝ} :
    0 ≤ leftWeight a r k A x ∧ leftWeight a r k A x ≤ frontWeight a r k A x := by
  unfold leftWeight frontWeight
  split <;> exact ⟨by positivity,by first | exact le_rfl | positivity⟩

theorem left_mem {x : S} {a : Axes S} {A : ℝ} (hx : leftWeight a r k A x ≠ 0) :
    highEdge a r k x := by
  by_contra he
  exact hx (ite_eq_right he)

theorem left_ball (ha : Axial a o) {x : Torus L} {A : ℝ}
    (hx : leftWeight a r k A x ≠ 0) :
    ballOn {x} (leftRadius a r k x) ⊆ cutPart a r k false := by
  have hg := left_mem hx
  intro y hy
  have hxy : torusDist x y ≤ leftRadius a r k x := by simpa [ballOn] using hy
  have hs := axial_shift ha hxy
  rw [cutPart_iff]
  simp only [highEdge,cutLevel,Bool.false_eq_true,ite_false,leftRadius,radialGap,offset] at hg hs ⊢
  omega

theorem front_ratio (ha : Axial a o) {A : ℝ} (hA : 1 ≤ A)
    {x y : Torus L} (hxy : (torusDist y x:ℝ) ≤ H) :
    frontWeight a r k A x ≤ Real.exp ((301*A+1)*H) * frontWeight a r k A y := by
  obtain ⟨_,h₁,h₂,_⟩ := axial_shift ha (le_refl (torusDist y x))
  have hu : (a.R x:ℝ) ≤ a.R y + H :=
    (by exact_mod_cast h₁ : (a.R x:ℝ) ≤ a.R y + (torusDist y x:ℝ)).trans (by gcongr)
  have hv : (a.d y:ℝ) ≤ a.d x + H :=
    (by exact_mod_cast h₂ : (a.d y:ℝ) ≤ a.d x + (torusDist y x:ℝ)).trans (by gcongr)
  rw [frontWeight,frontWeight,← Real.exp_add,Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hu (show 0 ≤ A by linarith),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ A by linarith)]

theorem front_inside {A : ℝ} (_hA : 1 ≤ A) {x : Torus L} (hx : highEdge a r k x) :
    frontWeight a r k A x =
      Real.exp (A*(radialGap a r k false x:ℝ) - k - a.d x) := by
  have he : ((radialGap a r k false x):ℝ) + (300*r + (100*k + a.d x:ℝ)) = 300*a.R x := by
    exact_mod_cast (show radialGap a r k false x + (300*r + (100*k + a.d x)) = 300*a.R x by
      simp only [radialGap,offset,highEdge,Bool.false_eq_true,ite_false] at hx ⊢; omega)
  rw [frontWeight,← he,add_sub_cancel_right]

theorem pad_site {A : ℝ} (ha : 1 ≤ A) (x : Torus L) :
    frontWeight a r k A x - leftWeight a r k A x ≤ tailWeight a r k x := by
  unfold leftWeight tailWeight
  split
  · rw [sub_self]; positivity
  next hx =>
    have he : ((radialGap a r k false x):ℝ) + 300*a.R x = (300*r + (100*k + a.d x:ℝ)) := by
      exact_mod_cast (show radialGap a r k false x + 300*a.R x = 300*r + (100*k + a.d x) by
        simp only [radialGap,offset,highEdge,Bool.false_eq_true,ite_false] at hx ⊢; omega)
    rw [sub_zero,frontWeight,← Real.exp_add,← Real.exp_add,Real.exp_le_exp,← he]
    nlinarith [le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (radialGap a r k false x)) ha]

def gramRate (A : ℝ) := 301*(A+1)

theorem gram_site {A : ℝ} (ha : 1 ≤ A) (x : Torus L) :
    leftWeight a r k A x * Real.exp (-gramRate A * leftRadius a r k x) ≤
      Real.exp (gramRate A) * tailWeight a r k x := by
  by_cases hx : highEdge a r k x
  · have h : (radialGap a r k false x:ℝ) ≤ 301*((leftRadius a r k x:ℝ)+1) := by
      exact_mod_cast (show radialGap a r k false x ≤ 301*(leftRadius a r k x + 1) by
        unfold leftRadius; omega)
    rw [leftWeight,ite_eq_left hx,front_inside ha hx,tailWeight,← Real.exp_add,← Real.exp_add,
      ← Real.exp_add,← Real.exp_add,Real.exp_le_exp,gramRate]
    linarith [mul_le_mul_of_nonneg_left h (show 0 ≤ A+1 by linarith)]
  · rw [leftWeight,ite_eq_right hx,zero_mul]
    unfold tailWeight
    positivity

theorem tail_sum (ha : Axial a o) (r k : ℕ) :
    ∑ x, tailWeight a r k x ≤ Real.exp (-(k:ℝ))*64 := by
  unfold tailWeight
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (crossing_sum ha r k false) (Real.exp_pos _).le

theorem pad_sum (ha : Axial a o) {A : ℝ} (hA : 1 ≤ A)
    (hd : ∀ x, e.dim x ≤ ⌈H⌉₊) (r k : ℕ) :
    padCost e (leftWeight a r k A) (frontWeight a r k A) ≤ 64 * (2*(⌈H⌉₊:ℝ)^2) := by
  unfold padCost
  have h : ∑ x, tailWeight a r k x ≤ 64 :=
    (tail_sum ha r k).trans (mul_le_of_le_one_left (by norm_num)
      (Real.exp_le_one_iff.mpr (by simp)))
  apply le_trans _ (mul_le_mul_of_nonneg_right h (show 0 ≤ 2*(⌈H⌉₊:ℝ)^2 by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => mul_le_mul (pad_site hA x) ?_ (by positivity)
    (by unfold tailWeight; positivity)
  gcongr
  exact hd x

def gaugeSpeed (H A : ℝ) := bandSpeed H (301*A+1) * (1+64*(2*(⌈H⌉₊:ℝ)^2))

theorem gauge_driver (ha : Axial a o) {A : ℝ} (hA : 1 ≤ A)
    (hd : ∀ x, e.dim x ≤ ⌈H⌉₊) (r k : ℕ) :
    0 ≤ gaugeSpeed H A ∧ Nonempty (SpeedInput e H (leftWeight a r k A) (gaugeSpeed H A)) := by
  have hp : 0 ≤ bandSpeed H (301*A+1) := by
    unfold bandSpeed speed
    have hj : 0 ≤ (boxBounds 2 ⌈H⌉₊ H H ⌈H⌉₊ 1).J₀ :=
      zero_le_one.trans (boxBounds 2 ⌈H⌉₊ H H ⌈H⌉₊ 1).hJ
    positivity
  unfold gaugeSpeed
  refine ⟨by positivity,⟨frontWeight a r k A,301*A+1,fun x => (left_nn x).2,
    fun _ _ h => front_ratio ha hA h,?_,?_⟩⟩
  · exact le_mul_of_one_le_right hp (le_add_of_nonneg_right (by positivity))
  · exact mul_le_mul_of_nonneg_left ((pad_sum ha hA hd r k).trans
      (le_add_of_nonneg_left zero_le_one)) hp

end TwoD.B

