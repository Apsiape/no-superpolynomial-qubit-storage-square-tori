import LaneD.Moving
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B
variable {K X Y : Op ι} {Q : Op (ι × κ)} {z : ℂ} {p q M N : ℝ}

variable [Nonempty ι] {V : Op ι} {s t : ℝ} {H : ℝ → Op ι}

theorem frame_left (hs : 0 ≤ s) (h : ∀ x ∈ Icc (0:ℝ) 1,
    ∀ u ∈ Icc 0 s, ‖kick (K+x • V) u V‖ ≤ M)
    (hh : Continuous H) (hg : ∀ x ∈ Icc (0:ℝ) 1, ‖kick (K+x • V) s (H x)‖ ≤ N)
    (hm : 0 ≤ M) (hn : 0 ≤ N) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖boltz (-s) (K+t • V) * leftFlow H t * boltz s K‖ ≤ Real.exp (s*M + N) := by
  let Y (x : ℝ) := boltz (-s) (K+x • V) * leftFlow H x * boltz s K
  let D (x : ℝ) := tangent (K+x • V) V s + kick (K+x • V) s (H x)
  have hd (x) : HasDerivAt Y (D x * Y x) x := by
    convert! ((frame_pos_deriv K V s x).mul (left_deriv hh x)).mul_const (boltz s K) using 1
    simp only [Y,D,kick,add_mul,mul_assoc,← mul_assoc (boltz s _) (boltz (-s) _),
      boltz_pair,one_mul]
  refine gronwall_unit (by simp [Y,left_zero,boltz_pair']) hd (by positivity) ?_ ht
  intro x hx
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add (tangent_bound hs (h x hx)) (hg x hx))) (norm_nonneg _))

theorem frame_right (hs : 0 ≤ s) (h : ∀ x ∈ Icc (0:ℝ) 1,
    ∀ u ∈ Icc 0 s, ‖kick (K+x • V) u V‖ ≤ M)
    (hh : Continuous H) (hg : ∀ x ∈ Icc (0:ℝ) 1, ‖kick (K+x • V) s (H x)‖ ≤ N)
    (hm : 0 ≤ M) (hn : 0 ≤ N) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖boltz (-s) K * rightFlow H t * boltz s (K+t • V)‖ ≤ Real.exp (s*M + N) := by
  let Y (x : ℝ) := boltz (-s) K * rightFlow H x * boltz s (K+x • V)
  let D (x : ℝ) := kick (K+x • V) s (H x) + -tangent (K+x • V) V s
  have hd (x) : HasDerivAt Y (Y x * D x) x := by
    convert! ((right_deriv hh x).const_mul (boltz (-s) K)).mul (frame_neg_deriv K V s x) using 1
    simp only [Y,D,kick,mul_add,mul_assoc,← mul_assoc (boltz s _) (boltz (-s) _),
      boltz_pair,one_mul]
  refine gronwall_unit (by simp [Y,right_zero,boltz_pair']) hd (by positivity) ?_ ht
  intro x hx
  rw [mul_comm (s*M+N)]
  apply (norm_mul_le _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_add_le _ _).trans
  rw [norm_neg,add_comm (s*M)]
  exact add_le_add (hg x hx) (tangent_bound hs (h x hx))

theorem kick_neg (K X : Op ι) (s : ℝ) : kick K s (-X) = -kick K s X := by
  simp only [kick,mul_neg,neg_mul]

theorem left_framed_inverse (hs : 0 ≤ s) (h : ∀ x ∈ Icc (0:ℝ) 1,
    ∀ u ∈ Icc 0 s, ‖kick (K+x • V) u V‖ ≤ M)
    (hh : Continuous H) (hg : ∀ x ∈ Icc (0:ℝ) 1, ‖kick (K+x • V) s (H x)‖ ≤ N)
    (hm : 0 ≤ M) (hn : 0 ≤ N) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖boltz (-s) K * (leftFlow H t)⁻¹ * boltz s (K+t • V)‖ ≤ Real.exp (s*M + N) := by
  rw [left_inv hh]
  exact frame_right hs h hh.neg (fun x hx => by simpa only [Pi.neg_apply,kick_neg,norm_neg] using hg x hx) hm hn ht

theorem right_framed_inverse (hs : 0 ≤ s) (h : ∀ x ∈ Icc (0:ℝ) 1,
    ∀ u ∈ Icc 0 s, ‖kick (K+x • V) u V‖ ≤ M)
    (hh : Continuous H) (hg : ∀ x ∈ Icc (0:ℝ) 1, ‖kick (K+x • V) s (H x)‖ ≤ N)
    (hm : 0 ≤ M) (hn : 0 ≤ N) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖boltz (-s) (K+t • V) * (rightFlow H t)⁻¹ * boltz s K‖ ≤ Real.exp (s*M + N) := by
  rw [right_inv hh]
  exact frame_left hs h hh.neg (fun x hx => by simpa only [Pi.neg_apply,kick_neg,norm_neg] using hg x hx) hm hn ht

end TwoD.D
