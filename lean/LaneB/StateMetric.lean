import LaneB.Register
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


def stateCost (D X : Op ι) := Real.sqrt (mass (amp X D))

def gapCost (D X Y : Op ι) := stateCost D (X-Y)

theorem state_gram (W X : Op ι) : stateCost (W * Wᴴ) X = rightNorm W X := by
  have he : amp X (W*Wᴴ) = X*W*(X*W)ᴴ := by simp only [amp,conjTranspose_mul,mul_assoc]
  rw [stateCost,he,mass_amp]
  rfl

theorem state_root {D : Op ι} (hd : 0 ≤ D) (X : Op ι) :
    stateCost D X = rightNorm (CFC.sqrt D) X := by rw [← state_gram,sqrt_gram _ hd]

theorem state_add {D : Op ι} (hd : 0 ≤ D) (A B : Op ι) :
    stateCost D (A+B) ≤ stateCost D A + stateCost D B := by
  simp only [state_root hd,rightNorm,add_mul]
  exact hs_add _ _

theorem gap_triangle {D : Op ι} (hd : 0 ≤ D) (X Y Z : Op ι) :
    gapCost D X Z ≤ gapCost D X Y + gapCost D Y Z := by
  simpa only [gapCost,sub_add_sub_cancel] using state_add hd (X-Y) (Y-Z)

theorem gap_flip (D X Y : Op ι) : gapCost D X Y = gapCost D Y X := by
  unfold gapCost stateCost amp
  rw [← neg_sub Y X,conjTranspose_neg,neg_mul,neg_mul_neg]

theorem state_left {D : Op ι} (hd : 0 ≤ D) {A : Op ι} (ha : ‖A‖ ≤ 1) (B : Op ι) :
    stateCost D (A*B) ≤ stateCost D B := by
  rw [state_root hd,state_root hd,rightNorm,rightNorm,mul_assoc]
  exact (hs_left _ _).trans (mul_le_of_le_one_left (hs_nn _) ha)

theorem gap_left {D : Op ι} (hd : 0 ≤ D) {A : Op ι} (ha : ‖A‖ ≤ 1) (B C : Op ι) :
    gapCost D (A*B) (A*C) ≤ gapCost D B C := by
  rw [gapCost,← mul_sub]
  exact state_left hd ha _

theorem mass_out (X : Op (ι × κ)) : mass (trOut X) = mass X := by
  simp only [mass,trace,diag_apply,trOut,of_apply,Fintype.sum_prod_type]

theorem state_lift (D : Op (ι × κ)) (X : Op ι) :
    stateCost D (liftR κ X) = stateCost (trOut D) X := by
  rw [stateCost,← mass_out,liftR,trOut_amp,stateCost]

theorem gap_lift (D : Op (ι × κ)) (X Y : Op ι) :
    gapCost D (liftR κ X) (liftR κ Y) = gapCost (trOut D) X Y := by
  rw [gapCost,← lift_sub,state_lift,gapCost]

theorem gap_outside {D E : Op (ι × κ)} (h : trOut D = trOut E) (X Y : Op ι) :
    gapCost D (liftR κ X) (liftR κ Y) = gapCost E (liftR κ X) (liftR κ Y) := by
  rw [gap_lift,gap_lift,h]

theorem gap_change {D : Op ι} {E : Op κ} (hd : 0 ≤ D) (he : 0 ≤ E)
    {X Y U V : Op ι} {X' Y' U' V' : Op κ} {d : ℝ}
    (hx : gapCost D X U ≤ 2*d) (hy : gapCost D Y V ≤ 2*d)
    (hx' : gapCost E X' U' ≤ 2*d) (hy' : gapCost E Y' V' ≤ 2*d)
    (ho : gapCost D U V = gapCost E U' V') :
    gapCost D X Y ≤ gapCost E X' Y' + 8*d := by
  rw [gap_flip D Y V] at hy
  rw [gap_flip E X' U'] at hx'
  linarith [gap_triangle hd X U Y,gap_triangle hd U V Y,gap_triangle he U' X' V',
    gap_triangle he X' Y' V']


end TwoD.B
