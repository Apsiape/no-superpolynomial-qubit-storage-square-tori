import LaneD.Distant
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

theorem bracket_out {s : Finset S} {Y Z : Alg d} (hy : Supported d sᶜ Y)
    (hz : Supported d s Z) (X : Alg d) : ‖bracket Y X‖ ≤ 2*‖Y‖*‖X-Z‖ := by
  have he : bracket Y X = bracket Y (X-Z) := by
    rw [bracket,bracket,mul_sub,sub_mul,((supported_prod _ _ _ _ hy hz).2 disjoint_compl_left).eq]
    abel
  rw [he]
  exact bracket_norm _ _

def signal (d₀ : ℕ) (r J : ℝ) (z : ℕ) (q : ℝ) := speed (boxBounds 2 d₀ r J z 1) q r

theorem cut_offsite (hq : 0 ≤ q) (hy : |y| ≤ 1/2) (hs : Sheet d₀ r J z F)
    {s W : Finset (Torus L)} {V K : Alg e} (hk : K.IsHermitian)
    (hv : Supported e s V) (hd : Supported e Wᶜ (energy F - K))
    {j : ℕ} (hw : ballOn s j ⊆ W) {a b : ℝ} (ha : (s.card:ℝ)*‖V‖ ≤ a)
    (hb : ‖energy F - K‖ ≤ b) :
    ‖cutIntegral y (energy F) V - cutIntegral y K V‖ ≤
      2*b*(2*(d₀:ℝ)^2 * a * exp (-q*j))*kernelCost y (|signal d₀ r J z q|+1) := by
  have h₁ := (norm_nonneg _).trans hb
  have h₂ := (show 0 ≤ (s.card:ℝ)*‖V‖ by positivity).trans ha
  refine cut_difference (energy_hermitian _) hk hy (by positivity)
    (distant_change hk (by positivity) fun u => ?_)
  apply (bracket_out hd (supported_mono hw (trunc_supported s j _)) _).trans
  rw [mul_assoc (2*b)]
  refine mul_le_mul (by gcongr) ?_ (norm_nonneg _) (by positivity)
  rw [← turn_evolve (energy_hermitian F)]
  apply (locality_turn hq hs hv j u).trans
  rw [mul_assoc (2 * (d₀:ℝ)^2 * a),← Real.exp_add,signal,
    show -q*(j:ℝ) + speed (boxBounds 2 d₀ r J z 1) q r*|u| =
      speed (boxBounds 2 d₀ r J z 1) q r*|u|-q*j by ring, mul_assoc (2*(d₀:ℝ)^2)]
  gcongr

theorem cut_projected (hq : 0 ≤ q) (hy : |y| ≤ 1/2) (hs : Sheet d₀ r J z F)
    {s W : Finset (Torus L)} {V : Alg e}
    (hv : Supported e s V) {j : ℕ} (hw : ballOn s j ⊆ W)
    {a : ℝ} (ha : (s.card:ℝ)*‖V‖ ≤ a) :
    ‖cutIntegral y (energy F) V - projectOnto e W (cutIntegral y (energy F) V)‖ ≤
      2*(decayCost y d₀ r J z q * a * exp (-q*j)) := by
  apply (avg_from_trunc (s := Wᶜ) (by rw [compl_compl]; exact supported_mono hw (trunc_supported s j (cutIntegral y (energy F) V))) _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (cut_tail hq hy hs hv j).trans
  rw [mul_assoc (decayCost ..)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (decayCost_nn ..)) (exp_pos _).le

end TwoD.D
