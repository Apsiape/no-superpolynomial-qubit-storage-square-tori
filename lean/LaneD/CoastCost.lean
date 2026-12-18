import LaneD.FloorOrder
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

variable {τ : Type} [Fintype τ] [DecidableEq τ]
variable {L h k n m d₀ z : ℕ} {e : Sites (Torus L)} {s : Finset (Torus L)}
  {r J β : ℝ} {F : Interaction e}
variable {b : CoastParams} {p : Coast s b.span ⌈b.range⌉₊ h k}
  {q : Config e ≃ (ι × κ)} {P Y : Op ι} {W : Op (ι × κ)}

theorem drift_lower {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hx' : x ≤ 3) :
    x ≤ 2*annulusDrift x y := by
  have h : x ≤ (1+y)*(1+x)*(1+y)-1 := by
    have h₁ : 1+x ≤ (1+y)*(1+x) := le_mul_of_one_le_left (by positivity) (by linarith)
    linarith [h₁.trans (le_mul_of_one_le_right (by positivity) (show 1 ≤ 1+y by linarith))]
  have hs : (annulusDrift x y)^2 = (1+y)*(1+x)*(1+y)-1 :=
    Real.sq_sqrt (hx.trans h)
  nlinarith [show 0 ≤ annulusDrift x y from Real.sqrt_nonneg _]

theorem coast_charge {c : ℝ} (u : RimBudget b c k) :
    let a := b.gramFee c k
    let d := 3*b.bandCost c k
    let f := 6*b.err k
    f + (d+a) + f ≤ 2*b.price c k ∧ 8*b.err k ≤ b.price c k := by
  intro a d f
  have ha : 0 ≤ a := b.gram_nn u.pos k
  have hd : 0 ≤ d := mul_nonneg (by norm_num) (b.band_nn u.pos k)
  have he := b.err_nn k
  have h := drift_lower hd (show 0 ≤ f from mul_nonneg (by norm_num) he)
    (by unfold d;linarith [u.band])
  change _ ≤ 2*(2*a+(2*annulusDrift d f + 8*b.err k)) ∧
    _ ≤ 2*a+(2*annulusDrift d f + 8*b.err k)
  unfold f at *
  constructor <;> linarith

theorem reduced_floor {X : Op (Config e)} {D C : Op (ι × κ)} {a y t : ℝ} (ha : 0 ≤ a)
    (hy : 0 ≤ y) (ht : 0 ≤ t)
    (hp : 0 ≤ X) (hd : 0 ≤ D) (hr : Close y (amp C (liftR κ (trOut D))) D)
    (hh : X ≤ (1+t) • inBasis q D) (hu : inBasis q D ≤ (1+t) • X) :
    CoversMass (t+(y+a)+t) X (pushState (inFamily q (reduced a C)) X) := by
  have h₀ : 0 ≤ inBasis q D := inBasis_le q hd
  have h₁ := CoversMass.of_upper hp h₀ hh
  have h₂ : CoversMass (y+a) (inBasis q D) (pushState (inFamily q (reduced a C)) (inBasis q D)) := by
    rw [inBasis_push]
    exact inBasis_le q (CoversMass.of_reduced ha hy hd hr)
  have h₃ := (CoversMass.of_upper h₀ hp hu).push (inFamily q (reduced a C))
  exact CoversMass.chain hp (by positivity) ht (push_pos _ hp)
    (CoversMass.chain hp ht (by positivity) (push_pos _ h₀) h₁ h₂) h₃

end TwoD.D
