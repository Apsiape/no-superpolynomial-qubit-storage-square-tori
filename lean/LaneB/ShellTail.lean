import LaneB.Bins
import LaneB.EchoCompare
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J : ℝ}

theorem shell_remainder {s : Finset (Torus L)} (hs : s.Nonempty) (X : Alg e) (j : ℕ) :
    X - truncate s j X = ∑ i ∈ Finset.range L, shell s X (j+i+1) := by
  have he : truncate s (j+L) X = X := by
    obtain ⟨x,hx⟩ := hs
    have hf : ballOn s (j+L) = Finset.univ :=
      Finset.eq_univ_of_forall fun y => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,x,hx,(torus_le _ _).trans (Nat.le_add_left _ _)⟩
    rw [truncate,hf,Finset.compl_univ,avg_empty]
  have h := shell_sum s X (j+L)
  rw [he,show j+L+1 = j+1+L by omega,Finset.sum_range_add,shell_sum] at h
  conv_lhs => lhs; rw [← h]
  rw [add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro i _
  rw [show j+1+i=j+i+1 by omega]

def OnBalls (s : Finset (Torus L)) (P : Super (Config e)) (B k : ℝ) :=
  ∀ n : ℕ, ∀ Y, Supported e (ballOn s n) Y → ‖P Y‖ ≤ B * Real.exp (k*n) * ‖Y‖

theorem shell_tail {s : Finset (Torus L)} (hs : s.Nonempty) {X : Alg e}
    {P : Super (Config e)} {B k C g : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ k) (hg : 0 ≤ g)
    (hp : OnBalls s P B k)
    (h : ∀ j : ℕ, ‖X-truncate s j X‖ ≤ C * Real.exp (-(g+k+1)*j)) (j : ℕ) :
    ‖P (X-truncate s j X)‖ ≤ 4*B*C*Real.exp (k-g*j) := by
  have hc : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  rw [shell_remainder hs,map_sum]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ Finset.range L, Real.exp (-1*(i:ℝ)) * (2*B*C*Real.exp (k-g*j)) := by
      apply Finset.sum_le_sum
      intro i _
      apply (hp _ _ (shell_supported s X (j+i+1))).trans
      apply (mul_le_mul_of_nonneg_left
        (shell_bound s X (by positivity) h (j+i)) (by positivity : 0 ≤ B * Real.exp _)).trans
      calc
        _ = 2*B*C*(Real.exp (k*↑(j+i+1)) * Real.exp (-(g+k+1)*↑(j+i))) := by ring
        _ ≤ 2*B*C*(Real.exp (-1*(i:ℝ)) * Real.exp (k-g*j)) := by
          rw [← Real.exp_add,← Real.exp_add]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.exp_le_exp.mpr
          push_cast
          nlinarith [mul_nonneg hg (Nat.cast_nonneg (α := ℝ) i)]
        _ = _ := by ring
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      apply (mul_le_mul_of_nonneg_right (exp_tail_sum (q := 1) le_rfl L)
        (by positivity : 0 ≤ 2*B*C*Real.exp (k-g*j))).trans_eq
      ring

def realSpeed (d₀ : ℕ) (r J : ℝ) (z : ℕ) (q : ℝ) :=
  |speed (boxBounds 2 d₀ r J z 1) q r|

theorem evolved_tail {s : Finset (Torus L)} (hs : s.Nonempty) {V : Alg e} (hv : Supported e s V)
    {h : Interaction e} (hh : Sheet d₀ r J z h)
    {P : Super (Config e)} {B k g : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ k) (hg : 0 ≤ g)
    (hp : OnBalls s P B k) (j : ℕ) (t : ℝ) :
    let X := evolve (energy h) V t
    ‖P (X - truncate s j X)‖ ≤ 8 * B * d₀^2 * s.card * ‖V‖ *
      Real.exp (k + realSpeed d₀ r J z (g+k+1)*|t| - g*j) := by
  let v := speed (boxBounds 2 d₀ r J z 1) (g+k+1) r
  let C := 2 * (d₀:ℝ)^2 * s.card * ‖V‖ * Real.exp (v*|t|)
  intro X
  have he (n : ℕ) : ‖X-truncate s n X‖ ≤ C * Real.exp (-(g+k+1)*n) := by
    dsimp [C,X]
    rw [← turn_evolve (energy_hermitian h),mul_assoc _ (Real.exp _),← Real.exp_add,
      neg_mul,← sub_eq_add_neg]
    exact locality_turn (by positivity) hh hv n t
  apply (shell_tail hs hb hk hg hp he j).trans
  calc
    _ = 8*B*d₀^2*s.card*‖V‖ * Real.exp (k+v*|t|-g*j) := by
      rw [show k+v*|t|-g*j = v*|t|+(k-g*j) by ring,Real.exp_add]
      unfold C
      ring
    _ ≤ _ := by
      gcongr
      exact le_abs_self _

end TwoD.B
