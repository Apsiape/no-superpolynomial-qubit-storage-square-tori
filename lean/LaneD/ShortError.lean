import LaneD.Dual
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A TwoD.B

def powerError (K ρ X : Op ι) (z : ℂ) := err K z (powM ρ z) X

theorem slab_error {l u : ℝ} {K : Op ι} (hk : K.IsHermitian) (ρ X : Op ι) :
    OnStrip l u (powerError K ρ X) := by
  have hp := slab_pow (l := l) (u := u) ρ id id differentiable_id continuous_id (fun _ => rfl)
  have hc := slab_ce (l := l) (u := u) K hk id id differentiable_id continuous_id (fun _ => rfl)
  have hd := slab_ce (l := l) (u := u) K hk (fun z => -z) (fun y => -y)
    differentiable_id.neg continuous_neg (fun z => Complex.neg_re z)
  exact slab_sub (slab_mul (slab_const X) hp)
    (slab_mul hp (slab_mul (slab_mul hc (slab_const X)) hd))

theorem error_left {K : Op ι} (hk : K.IsHermitian) (ρ X : Op ι)
    (z : ℂ) (hz : z.re = 0) : ‖powerError K ρ X z‖ ≤ 2*‖X‖ := by
  have hq := unitary_bound (powM_unitary ρ hz)
  have ha : ‖move K z X‖ ≤ ‖X‖ := by
    have h := Complex.re_add_im z
    rw [hz,Complex.ofReal_zero,zero_add] at h
    have h' : ce K z ∈ unitary (Op ι) := by rw [← h];exact ce_unitary hk _
    have h'' : ce K (-z) ∈ unitary (Op ι) := by
      rw [← h,← neg_mul,← Complex.ofReal_neg]; exact ce_unitary hk _
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (unitary_bound h'')).trans
      ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (unitary_bound h'))))
  rw [powerError,err,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hq))
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hq).trans ha)))

theorem short_error {K : Op ι} (hk : K.IsHermitian) (ρ X : Op ι)
    {s b L : ℝ} (hs : 0 < s) (hs' : s ≤ 1/4) (hb : 0 ≤ b)
    (hx : 2*‖X‖ ≤ L) {R : ℝ → ℝ}
    (hr : ∀ y, TwoD.hs (powerError K ρ X (vertical (1/2) y))^2 ≤ R y)
    (hi : Integrable (fun y => Real.exp (-b*|y|)*R y)) (v : ℝ)
    {f : ℂ → Op ι} (hf : DualTest f) :
    ‖trace (f (vertical s v) * powerError K ρ X (vertical s v))‖ ^ s⁻¹ ≤
      shortCost s b L * Real.exp (b*|v|) * ∫ y : ℝ, Real.exp (-b*|y|)*R y := by
  refine short_interpolate (slab_trace (slab_mul hf.slab (slab_error hk ρ X)))
    hs hs' hb (fun z hz => ((hf.left z hz _).trans (error_left hk ρ X z hz)).trans hx) ?_ hi v
  exact fun y => (pow_le_pow_left₀ (norm_nonneg _) (dual_mid hf (vertical_re _ _) _) 2).trans
    (hr y)

end TwoD.D
