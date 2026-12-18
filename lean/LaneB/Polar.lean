import LaneB.PolarEdge
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def EchoBound (A B W : Op ι) (c : ℝ) :=
  ∀ t : ℝ, ‖W * echo A B t * W⁻¹‖ ≤ Real.exp (c * (Real.exp |t| * |t|))

theorem polar_strip {A B W : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hw : IsUnit W) (hs : W.IsHermitian) {c : ℝ} (hc : 0 < c) (h : EchoBound A B W c) :
    StripBound (polarPath A B W) c := by
  refine ⟨polar_diff _ _ _,polar_bdd ha hb W,?_⟩
  intro z hz
  rcases hz with hz|hz
  · exact (polar_lower ha hb W hz).trans (Real.one_le_exp (by positivity))
  · have he : (1:ℂ)/2+z.im*Complex.I = z := by
      have hm := Complex.re_add_im z
      rw [hz] at hm
      push_cast at hm
      exact hm
    have e := polar_top_norm ha hb hw hs z.im
    rw [he] at e
    rw [e]
    simpa using h (-z.im)

theorem polar_compare {A B W : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (hw : IsUnit W) (hs : W.IsHermitian) {c : ℝ} (hc : 0 < c) (hc' : 2*diskCost*c ≤ 1)
    (h : EchoBound A B W c) (h' : EchoBound B A W c) :
    ‖zPolar (dressed A W) - zPolar (dressed B W)‖ ≤ 96 * Real.sqrt (diskError c) := by
  have he := polar_distance (polar_strip ha hb hw hs hc h) (polar_strip hb ha hw hs hc h')
    (polar_inv A B W) hc hc'
  rw [polar_at_half ha hb hw hs,polar_zero] at he
  let V : unitary (Op ι) := ⟨_,zPolar_unitary (dressed_unit hb hw)⟩
  have hi : zPolar (dressed B W) * (zPolar (dressed B W))ᴴ = 1 := V.property.2
  change ‖_ - (V:Op ι)‖ ≤ _
  rw [← CStarRing.norm_mul_coe_unitary _ (star V)]
  change ‖(zPolar (dressed A W) - zPolar (dressed B W)) * (zPolar (dressed B W))ᴴ‖ ≤ _
  rwa [sub_mul,hi]

theorem echo_majorize {A B W : Op ι} {r C c : ℝ} (hr : 1 ≤ r) (hc : 0 ≤ c)
    (hC : 0 ≤ C) (hl : 2*C ≤ c * Real.exp r)
    (h1 : ∀ t : ℝ, |t| ≤ r → ‖W * echo A B t * W⁻¹‖ ≤ Real.exp (c*|t|))
    (h2 : ∀ t : ℝ, r ≤ |t| → ‖W * echo A B t * W⁻¹‖ ≤ Real.exp (C*(1+|t|))) :
    EchoBound A B W c := by
  intro t
  rw [← mul_assoc c]
  rcases le_total |t| r with ht|ht
  · apply (h1 t ht).trans
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hc
      (Real.one_le_exp (abs_nonneg t))) (abs_nonneg _)
  · apply (h2 t ht).trans
    apply Real.exp_le_exp.mpr
    have h3 := hl.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) hc)
    linarith [mul_le_mul_of_nonneg_right h3 (abs_nonneg t),
      mul_le_mul_of_nonneg_left (hr.trans ht) hC]

end TwoD.B
