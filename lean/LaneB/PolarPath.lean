import LaneB.PolarFactor
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open Complex.HadamardThreeLines

def polarPath (A B W : Op ι) (z : ℂ) :=
  ce (zLog (dressed A W)) z * ce A z * (ce B (-z) * ce (zLog (dressed B W)) (-z))

theorem polar_diff (A B W : Op ι) : Differentiable ℂ (polarPath A B W) :=
  ((ce_diff (zLog (dressed A W))).mul (ce_diff A)).mul
    (((ce_diff B).comp (differentiable_id.neg (𝕜 := ℂ))).mul
      ((ce_diff (zLog (dressed B W))).comp (differentiable_id.neg (𝕜 := ℂ))))

theorem ce_pair (K : Op ι) (z : ℂ) : ce K z * ce K (-z) = 1 := by
  rw [← ce_add,add_neg_cancel,ce_zero]

theorem ce_pair_left (K : Op ι) (z : ℂ) : ce K (-z) * ce K z = 1 := by
  rw [← ce_add,neg_add_cancel,ce_zero]

theorem polar_inv (A B W : Op ι) (z : ℂ) :
    polarPath B A W z * polarPath A B W z = 1 := by
  unfold polarPath
  simp only [mul_assoc]
  rw [← mul_assoc (ce (zLog (dressed A W)) (-z)),ce_pair_left,one_mul,
    ← mul_assoc (ce A (-z)),ce_pair_left,one_mul,← mul_assoc (ce B z),ce_pair,one_mul,ce_pair]

theorem polar_zero (A B W : Op ι) : polarPath A B W 0 = 1 := by
  simp [polarPath,ce_zero]

theorem ce_vertical {K : Op ι} (hk : K.IsHermitian) (z : ℂ) :
    ‖ce K z‖ = ‖ce K z.re‖ := by
  let U : unitary (Op ι) := ⟨_,ce_unitary hk z.im⟩
  have h : ce K z = ce K z.re * ce K (z.im*Complex.I) := by
    rw [← ce_add,Complex.re_add_im]
  rw [h,CStarRing.norm_mul_coe_unitary _ U]

theorem ce_bound {K : Op ι} (hk : K.IsHermitian) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, |z.re| ≤ 1 → ‖ce K z‖ ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (((ce_diff K).continuous.comp Complex.continuous_ofReal).continuousOn
      (s := Set.Icc (-1:ℝ) 1))
  refine ⟨C,(norm_nonneg _).trans (hC 0 (by constructor <;> norm_num)),?_⟩
  intro z hz
  rw [ce_vertical hk]
  exact hC _ (abs_le.mp hz)

theorem polar_bdd {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian) (W : Op ι) :
    BddAbove ((norm ∘ polarPath A B W) '' verticalClosedStrip 0 (1/2)) := by
  obtain ⟨a,ha',h1⟩ := ce_bound (zLog_herm (dressed A W))
  obtain ⟨b,hb',h2⟩ := ce_bound ha
  obtain ⟨c,hc',h3⟩ := ce_bound hb
  obtain ⟨d,hd',h4⟩ := ce_bound (zLog_herm (dressed B W))
  refine ⟨a*b*(c*d),?_⟩
  rintro _ ⟨z,hz,rfl⟩
  have he : |z.re| ≤ 1 := by
    change z.re ∈ Set.Icc 0 (1/2) at hz
    rw [abs_le]
    constructor <;> linarith [hz.1,hz.2]
  have he' : |(-z).re| ≤ 1 := by simpa using he
  apply (norm_mul_le _ _).trans
  exact mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul (h1 z he) (h2 z he) (norm_nonneg _) ha'))
    ((norm_mul_le _ _).trans (mul_le_mul (h3 _ he') (h4 _ he') (norm_nonneg _) hc')) (norm_nonneg _)
    (by positivity)

theorem polar_lower {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    (W : Op ι) {z : ℂ} (hz : z.re = 0) : ‖polarPath A B W z‖ ≤ 1 := by
  have h (y : ℂ) (hy : y.re = 0) (K : Op ι) (hk : K.IsHermitian) : ce K y ∈ unitary (Op ι) := by
    have he := Complex.re_add_im y
    rw [hy,Complex.ofReal_zero,zero_add] at he
    exact he ▸ ce_unitary hk y.im
  apply unitary_bound
  have h' := h (-z) (by simp [hz])
  exact Submonoid.mul_mem _ (Submonoid.mul_mem _ (h z hz _ (zLog_herm _)) (h z hz _ ha))
    (Submonoid.mul_mem _ (h' _ hb) (h' _ (zLog_herm _)))

end TwoD.B
