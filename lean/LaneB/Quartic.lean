import LaneB.Barrier
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem polar (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun x : ℝ => x^(-(3:ℝ)/4)) (Set.Ioo 0 a) :=
  (intervalIntegral.integrableOn_Ioo_rpow_iff ha).mpr (by norm_num)

theorem quartic_deriv {f : ℂ → Op ι} (hf : Differentiable ℂ f)
    {p : ℝ → ℝ} {t u : ℝ} (hp : HasDerivAt p u t) :
    HasDerivAt (fun y => f (p y)) ((u:ℂ) • deriv f (p t)) t :=
  (hf _).hasDerivAt.scomp t hp.ofReal_comp

def WidthBound (f : ℂ → Op ι) (C : ℝ) : Prop :=
  ∀ x ∈ Set.Ioo (0:ℝ) (1/2),
    ‖deriv f x‖ * width x ≤ C * Real.sqrt (Real.sqrt (width x))

theorem quartic_step {f : ℂ → Op ι} (hf : Differentiable ℂ f)
    {C : ℝ} (hc : 0 ≤ C) (h : WidthBound f C)
    (p u : ℝ → ℝ) (hp : ∀ t, HasDerivAt p (u t) t)
    (hu : ∀ t ∈ Set.Icc (0:ℝ) 1, |u t| = t^3)
    (hw : ∀ t ∈ Set.Icc (0:ℝ) 1, width (p t) = t^4/4) :
    ‖f (p 1) - f (p 0)‖ ≤ 4 * C := by
  let v := fun t => ((u t):ℂ) • deriv f (p t)
  have he (t : ℝ) (_ : t ∈ Set.Icc (0:ℝ) 1) :
      HasDerivWithinAt (fun y => f (p y)) (v t) (Set.Icc (0:ℝ) 1) t :=
    (quartic_deriv hf (hp t)).hasDerivWithinAt
  have hv (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) : ‖v t‖ ≤ 4*C := by
    have ht' := Set.Ico_subset_Icc_self ht
    unfold v
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,hu t ht']
    rcases ht.1.eq_or_lt with hz|hz
    · subst t; simp; positivity
    have hw' := hw t ht'
    have hx : p t ∈ Set.Ioo (0:ℝ) (1/2) := by
      have : 0 < width (p t) := by rw [hw']; positivity
      obtain ⟨h1,h2⟩ := lt_min_iff.mp this
      exact ⟨h1,by linarith⟩
    have hs : Real.sqrt (Real.sqrt (width (p t))) ≤ t := by
      rw [Real.sqrt_le_iff,Real.sqrt_le_iff]
      refine ⟨hz.le,sq_nonneg _,?_⟩
      rw [hw']
      nlinarith [sq_nonneg (t^2)]
    have hb := (h (p t) hx).trans (mul_le_mul_of_nonneg_left hs hc)
    rw [hw'] at hb
    apply le_of_mul_le_mul_right _ hz
    linarith
  simpa using norm_image_sub_le_of_norm_deriv_le_segment' he hv 1 (by simp)

theorem quarter_range {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : t^4/4 ≤ 1/4 := by
  exact div_le_div_of_nonneg_right (pow_le_one₀ ht.1 ht.2) (by norm_num)

theorem quartic_distance {f : ℂ → Op ι} (hf : Differentiable ℂ f)
    {C : ℝ} (hc : 0 ≤ C) (h : WidthBound f C) : ‖f (1/2) - f 0‖ ≤ 8*C := by
  have h1 := quartic_step hf hc h (fun t => t^4/4) (fun t => t^3)
    (fun t => by convert! ((hasDerivAt_id' t).pow 4).div_const 4 using 1; norm_num)
    (fun t ht => abs_of_nonneg (pow_nonneg ht.1 _))
    (fun t ht => min_eq_left (by linarith [quarter_range ht]))
  have h2 := quartic_step hf hc h (fun t => 1/2 - t^4/4) (fun t => -(t^3))
    (fun t => by convert! (((hasDerivAt_id' t).pow 4).div_const 4).const_sub (1/2) using 1; norm_num)
    (fun t ht => by rw [abs_neg,abs_of_nonneg (pow_nonneg ht.1 _)])
    (fun t ht => by dsimp [width]; rw [sub_sub_cancel,min_eq_right (by linarith [quarter_range ht])])
  norm_num at h1 h2
  rw [norm_sub_rev] at h2
  exact (norm_sub_le_norm_sub_add_norm_sub _ (f (1/4)) _).trans (by linarith)

end TwoD.B
