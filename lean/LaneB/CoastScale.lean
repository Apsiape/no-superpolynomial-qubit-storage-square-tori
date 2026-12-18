import LaneB.RimBudget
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
def coastMin (m : ℕ) (B : ℝ) := 4+2*|B|+|B| * ((coastFit m : ℝ)+1)

theorem coast_extent {C B : ℝ} (hc : coastMin m B ≤ C) (hh : 1 ≤ h)
    {N : ℝ} (hn : 0 ≤ N) :
    2*(B*N*Real.exp (B*((coastFit m*h:ℕ)+1))) ≤ islandGrad C N h := by
  unfold coastMin at hc
  have hp : 0 ≤ |B| * ((coastFit m:ℝ)+1) := by positivity
  have hl : 2*B ≤ C := by linarith [le_abs_self B]
  have h₁ : 0 ≤ C := by linarith [abs_nonneg B]
  have h₂ : B*((coastFit m*h:ℕ)+(1:ℝ)) ≤ C*h := by
    push_cast
    calc
      _ ≤ |B| * ((coastFit m:ℝ)*h+1) := by gcongr; exact le_abs_self _
      _ ≤ |B| * ((coastFit m:ℝ)*h+h) := by gcongr; exact_mod_cast hh
      _ = |B| * ((coastFit m:ℝ)+1)*h := by ring
      _ ≤ C*h := mul_le_mul_of_nonneg_right (by linarith [abs_nonneg B]) (by positivity)
  rw [← mul_assoc,← mul_assoc,islandGrad]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hl hn) (Real.exp_le_exp.mpr h₂)
    (Real.exp_pos _).le (by positivity)

theorem coast_price {C B c q : ℝ} (hc : coastMin m B ≤ C) (hp : 0 < c) (hq : c ≤ q/11)
    (hh : h ≤ 11*k) (hl : 1 ≤ L) :
    Real.exp (-q*k) ≤ islandScale C c (TwoD.J.volume L) h := by
  unfold coastMin at hc
  have hh' : (h:ℝ) ≤ 11*k := by exact_mod_cast hh
  have hv : 1 ≤ TwoD.J.volume L := by
    unfold TwoD.J.volume
    exact_mod_cast one_le_pow₀ hl
  have hu : 1 ≤ C/4 := by linarith [abs_nonneg B,show 0 ≤ |B| * ((coastFit m:ℝ)+1) by positivity]
  apply le_trans _ (le_mul_of_one_le_left (Real.exp_pos _).le (one_le_mul_of_one_le_of_one_le hu hv))
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hh' hp.le,mul_le_mul_of_nonneg_right hq
    (Nat.cast_nonneg (α := ℝ) k)]

end TwoD.B

