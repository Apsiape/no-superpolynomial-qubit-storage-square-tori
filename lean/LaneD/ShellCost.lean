import LaneD.OtherWalls
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.B TwoD.X
open TwoD.J (Mesh vertex volume)
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z : ℕ} {r J β C q y : ℝ}

open Real
def shellCost (d₀ : ℕ) (r J : ℝ) (z : ℕ) (q y : ℝ) (h : ℕ) :=
  let a := localSize r J z h
  let t := exp (-q*↑(h/100))
  2*a*(2*(d₀:ℝ)^2 * a * t)*kernelCost y (|signal d₀ r J z q|+1) +
    2*(decayCost y d₀ r J z q * a * t)

theorem shell_rate (d₀ : ℕ) (r J : ℝ) (z : ℕ) (y : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ h : ℕ in atTop, shellCost d₀ r J z (200*(C+5)) y h ≤ exp (-C*h) := by
  let q := 200*(C+5)
  let A := X.density r J z
  let U := kernelCost y (|signal d₀ r J z q|+1)
  let V := decayCost y d₀ r J z q
  let b := 2*A*(2*(d₀:ℝ)^2 * A)*U
  let c := 2*(V*A)
  have ha : 0 ≤ A := X.density_nn ..
  have hv : 0 ≤ V := decayCost_nn ..
  have hc : 0 ≤ c := by unfold c; positivity
  filter_upwards [eventually_ge_atTop 200,eventually_ge_atTop ⌈b+c⌉₊] with h hh hh'
  have hj : (h:ℝ) ≤ 200*↑(h/100) := by exact_mod_cast (show h ≤ 200*(h/100) by omega)
  have hd : b+c ≤ exp h := ((Nat.le_ceil (b+c)).trans (Nat.cast_le.mpr hh')).trans
    (by linarith [Real.add_one_le_exp (h:ℝ)])
  have he : exp (2*h:ℝ) ≤ exp (4*h:ℝ) := exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) h])
  calc
    _ = (b*exp (4*h:ℝ) + c*exp (2*h:ℝ))*exp (-q*↑(h/100)) := by
      unfold shellCost localSize
      dsimp only [b,c,A,U,V,q]
      rw [show (4:ℝ)*h = h+h+(h+h:ℝ) by ring,show (2:ℝ)*h = h+(h:ℝ) by ring]
      simp only [Real.exp_add]
      ring
    _ ≤ ((b+c)*exp (4*h:ℝ))*exp (-q*↑(h/100)) := by rw [add_mul b c]; gcongr
    _ ≤ (exp h*exp (4*h:ℝ))*exp (-q*↑(h/100)) := by gcongr
    _ ≤ _ := by
      rw [← exp_add,← exp_add,exp_le_exp]
      unfold q
      linarith [mul_le_mul_of_nonneg_left hj (show 0 ≤ C+5 by positivity)]

end TwoD.D
