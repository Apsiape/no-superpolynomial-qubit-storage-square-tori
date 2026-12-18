import LaneA.Weight
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 200000


open Complex.HadamardThreeLines

def Wing (K : Op ι) (s : ℝ) (U : Op ι) (r : ℝ) : Prop :=
  ‖U‖ ≤ r ∧ ‖move K s U‖ ≤ r

theorem wing_one [Nonempty ι] (K : Op ι) (s : ℝ) : Wing K s 1 1 := by
  simp [Wing,move_one]

theorem wing_mul {K U V : Op ι} {s r t : ℝ} (hu : Wing K s U r) (hv : Wing K s V t) :
    Wing K s (U*V) (r*t) := by
  constructor
  · exact (norm_mul_le _ _).trans (mul_le_mul hu.1 hv.1 (norm_nonneg _)
      ((norm_nonneg _).trans hu.1))
  · rw [move_mul]
    exact (norm_mul_le _ _).trans (mul_le_mul hu.2 hv.2 (norm_nonneg _)
      ((norm_nonneg _).trans hu.2))

theorem wing_scale {K U : Op ι} {s r : ℝ} (hr : 0 < r) (hu : Wing K s U r) :
    Wing K s ((r:ℂ)⁻¹ • U) 1 := by
  unfold Wing
  rw [move_scale,norm_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hr,inv_mul_le_iff₀ hr,inv_mul_le_iff₀ hr,mul_one]
  exact hu

def wingLine (K U Y V : Op ι) (z : ℂ) :=
  vecHS (move K z U * (move K (-(1/4)) Y * G 1 K) * move K (-z) V)

theorem wingDiff (K U Y V : Op ι) : Differentiable ℂ (wingLine K U Y V) :=
  vecHS.differentiable.comp (((move_diff K U).mul_const _).mul
    ((move_diff K V).comp differentiable_id.neg))

theorem wing_right [Nonempty ι] {K : Op ι} (hk : K.IsHermitian) (U Y V : Op ι) (z : ℂ) :
    ‖wingLine K U Y V z‖ ≤ ‖move K z.re U‖ * ‖liftK K Y‖ * ‖move K (-z).re V‖ := by
  rw [wingLine,vecHS_norm,← move_norm hk z,← move_norm hk (-z)]
  apply (hs_right _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change _ ≤ _ * ‖vecHS _‖
  rw [vecHS_norm]
  exact hs_left _ _

theorem wing_bdd [Nonempty ι] {K : Op ι} (hk : K.IsHermitian) (U Y V : Op ι) (a : ℝ) :
    BddAbove ((norm ∘ wingLine K U Y V) '' verticalClosedStrip a 0) := by
  have hc (A : Op ι) : Continuous (fun x : ℝ => move K x A) :=
    (move_diff K A).continuous.comp Complex.continuous_ofReal
  let f := fun x : ℝ => ‖move K x U‖ * ‖liftK K Y‖ * ‖move K (-x : ℝ) V‖
  have hf : Continuous f := ((hc U).norm.mul continuous_const).mul ((hc V).comp continuous_neg).norm
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc a 0))
  refine ⟨M,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact (wing_right hk U Y V z).trans ((le_abs_self _).trans (hm z.re hz))

theorem wing_left [Nonempty ι] {K : Op ι} (hk : K.IsHermitian) {U V : Op ι} {s : ℝ}
    (hu : Wing K (-s) U 1) (hv : Wing K s V 1) (Y : Op ι) (z : ℂ)
    (hz : z.re = -(1/4+s)) : ‖wingLine K U Y V z‖ ≤ ‖Y‖ := by
  unfold wingLine
  rw [weighted_product]
  apply (liftK_le hk _).trans
  apply (norm_mul_le _ _).trans
  apply (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans
  rw [move_norm hk,move_norm hk (-(z+1/4)),Complex.neg_re,Complex.add_re,hz,
    show (1/4:ℂ).re = 1/4 by norm_num,show -(1/4+s)+1/4 = -s by ring,neg_neg]
  exact (mul_le_of_le_one_right (by positivity) hv.2).trans
    (mul_le_of_le_one_left (norm_nonneg _) hu.2)

theorem wing_est [Nonempty ι] (b : Bounds) {K : Op ι} (hk : K.IsHermitian)
    {U V : Op ι} (hu : Wing K (-(s₀ b/2)) U 1) (hv : Wing K (s₀ b/2) V 1) (Y : Op ι) :
    ‖liftK K (U * Y * V)‖ ≤ ‖Y‖^(1-alpha b) * ‖liftK K Y‖^(alpha b) := by
  let a := -(1/4+s₀ b/2)
  have ha := s₀_pos b
  have h (z : ℂ) (hz : z.re = 0) : ‖wingLine K U Y V z‖ ≤ ‖liftK K Y‖ := by
    apply (wing_right hk U Y V z).trans
    rw [Complex.neg_re,hz,neg_zero,Complex.ofReal_zero,move_zero,move_zero]
    exact (mul_le_of_le_one_right (by positivity) hv.1).trans
      (mul_le_of_le_one_left (norm_nonneg _) hu.1)
  have ht : ((-(1/4):ℂ).re - a) / (0-a) = alpha b := by
    unfold a alpha
    norm_num
    field_simp
    ring
  have hi := norm_le_interp_of_mem_verticalClosedStrip' (z := -(1/4))
    (show a < 0 by unfold a; linarith)
    (show (-(1/4):ℂ).re ∈ Icc a 0 by unfold a; norm_num; linarith)
    (wingDiff K U Y V).diffContOnCl (wing_bdd hk U Y V a)
    (fun z hz => wing_left hk hu hv Y z hz) h
  rw [ht,wingLine,weighted_product,neg_add_cancel,neg_zero,move_zero,move_zero] at hi
  exact hi

end TwoD.A

