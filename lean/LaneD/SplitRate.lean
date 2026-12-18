import LaneD.UniformSplit
import LaneJ.Ledger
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
open TwoD.J (width small_exp recordK tiny)

def splitConstant (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β : ℝ) :=
  (d₀:ℝ)^2*(2*testCost d₀ r (β*J) z) + (14 + (8+5)) +
    2*(4*(recordK 10000*67))

theorem split_pos (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β : ℝ) :
    0 < splitConstant d₀ r J z β := by
  have := X.testCost_nn (d₀ := d₀) (r := r) (J := β*J) (z := z)
  have := TwoD.J.recK_nn 10000
  unfold splitConstant
  positivity

theorem split_rate (d₀ : ℕ) (r J : ℝ) (z : ℕ) (β : ℝ)
    {D γ : ℝ} (hD : 80000 ≤ D) (hγ : 0 < γ) (hd : 10 ≤ γ*D) (hL : 1 ≤ volume L) :
    splitCost d₀ r J z β γ L (width D (volume L)) ≤
      splitConstant d₀ r J z β * volume L ^ (-9:ℝ) := by
  let N := volume L
  let h := width D N
  have hn : 1 ≤ N := hL
  have hp : 0 < N := by linarith
  have h₀ : 0 ≤ D := by linarith
  have h1 : exp (-(h:ℝ)) ≤ N ^ (-10:ℝ) := by
    simpa only [neg_mul,one_mul] using small_exp h₀ hn zero_le_one
      (by linarith : (10:ℝ) ≤ 1*D)
  have h2 := small_exp h₀ hn (by norm_num : (0:ℝ) ≤ 6) (by linarith : (10:ℝ) ≤ 6*D)
  have h3 := small_exp h₀ hn hγ.le hd
  have h4 := small_exp h₀ hn (by norm_num : (0:ℝ) ≤ 1/8000) (by linarith : (10:ℝ) ≤ (1/8000)*D)
  have h5 : 14 * exp (-(h:ℝ)) ≤ N * (14*N^(-10:ℝ)) :=
    (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans (le_mul_of_one_le_left (by positivity) hn)
  have hk := TwoD.J.recK_nn 10000
  have ht := X.testCost_nn (d₀ := d₀) (r := r) (J := β*J) (z := z)
  have he : N^(-9:ℝ) = N^(-10:ℝ) * N := by
    rw [← rpow_add_one hp.ne',show (-10:ℝ)+1 = -9 by norm_num]
  calc
    _ ≤ N * (d₀^2 * (2 * (testCost d₀ r (β*J) z * N^(-10:ℝ)))) +
        (N*(14*N^(-10:ℝ)) + N*(8*N^(-10:ℝ) + 5*N^(-10:ℝ))) +
        2 * (N * (4*(recordK 10000*(67*N^(-10:ℝ))))) := by
      unfold splitCost splitError junctionLoss tiny
      change N * _ + (14*exp (-(h:ℝ)) + N * _) + 2 * (N * _) ≤ _
      gcongr
    _ = _ := by
      change _ = splitConstant d₀ r J z β * N ^ (-9:ℝ)
      rw [he,splitConstant]
      ring

end TwoD.D
