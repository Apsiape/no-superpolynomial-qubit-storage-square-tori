import LaneB.FirstMoment
import LaneB.Turn
import LaneB.Duhamel
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

def pulse (H V : Op ι) (t : ℝ) : Op ι :=
  ∫ u : ℝ in 0..t, Complex.I • evolve H V u

def cutIntegral (y : ℝ) (H V : Op ι) :=
  ∫ t : ℝ, lineK y t • pulse H V t

theorem evolve_cont {T : Type} [TopologicalSpace T] {H : T → Op ι}
    (h : Continuous H) (V : Op ι) : Continuous (Function.uncurry (fun x => evolve (H x) V)) := by
  unfold Function.uncurry evolve wave
  apply Continuous.mul
  · apply Continuous.mul _ continuous_const
    apply matrix_exp_cont.comp
    exact continuous_snd.smul ((continuous_const (y := Complex.I)).smul (h.comp continuous_fst))
  · apply matrix_exp_cont.comp
    exact continuous_snd.neg.smul ((continuous_const (y := Complex.I)).smul (h.comp continuous_fst))

theorem pulse_cont (H V : Op ι) : Continuous (pulse H V) := by
  have hc : Continuous (evolve H V) :=
    continuous_iff_continuousAt.mpr fun t => (evolve_deriv H V t).continuousAt
  exact (intervalIntegral.differentiable_integral_of_continuous (a := 0)
    ((continuous_const (y := Complex.I)).smul hc)).continuous

theorem pulse_parameter {H : ℝ → Op ι} (hc : Continuous H) (V : Op ι) (t : ℝ) :
    Continuous fun x => pulse (H x) V t :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x u => Complex.I • evolve (H x) V u)
    ((continuous_const (y := Complex.I)).smul (evolve_cont hc V)) 0 t

theorem pulse_norm {H : Op ι} (hh : H.IsHermitian) (V : Op ι) (t : ℝ) :
    ‖pulse H V t‖ ≤ ‖V‖ * |t| := by
  unfold pulse
  simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t) (f := fun u => Complex.I • evolve H V u) (C := ‖V‖)
    (fun u _ => by rw [norm_smul,Complex.norm_I,one_mul,evolve_norm hh])

theorem pulse_majorized {H : Op ι} (hh : H.IsHermitian) (V : Op ι) (y t : ℝ) :
    ‖lineK y t • pulse H V t‖ ≤ ‖V‖ * (‖lineK y t‖ * |t|) := by
  rw [norm_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (pulse_norm hh V t) (norm_nonneg _)

theorem pulse_integrable {H : Op ι} (hh : H.IsHermitian) (V : Op ι) {y : ℝ}
    (hy : |y| ≤ 1/2) : Integrable fun t : ℝ => lineK y t • pulse H V t :=
  ((first_integrable hy).const_mul ‖V‖).mono'
    ((lineK_cont y).smul (pulse_cont _ _)).aestronglyMeasurable
    (ae_of_all _ (pulse_majorized hh V y))

theorem cut_integral_cont {H : ℝ → Op ι} (hc : Continuous H) (hh : ∀ x, (H x).IsHermitian)
    (V : Op ι) {y : ℝ} (hy : |y| ≤ 1/2) : Continuous fun x => cutIntegral y (H x) V := by
  exact continuous_of_dominated
    (F := fun x t => lineK y t • pulse (H x) V t)
    (fun _ => ((lineK_cont y).smul (pulse_cont _ _)).aestronglyMeasurable)
    (fun x => ae_of_all _ (pulse_majorized (hh x) V y)) ((first_integrable hy).const_mul ‖V‖)
    (ae_of_all _ fun t => (continuous_const (y := lineK y t)).smul (pulse_parameter hc V t))

def modeL (U : Matrix.unitaryGroup ι ℂ) (i j : ι) : Op ι →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => rotate U X i j
      map_add' := by intros; rw [map_add]; rfl
      map_smul' := by intros; rw [map_smul]; rfl }

theorem mode_calc {H : Op ι} (h : H.IsHermitian) (f : ℝ → ℂ) (V : Op ι) (i j : ι) :
    rotate h.eigenvectorUnitary (adCalc H f V) i j =
    f (h.eigenvalues i - h.eigenvalues j) * rotate h.eigenvectorUnitary V i j := by
  by_cases he : H = 0
  · have hz (k : ι) : h.eigenvalues k = 0 := by
      have hm := rotate_diag h
      have hz0 : rotate h.eigenvectorUnitary H = 0 := (congrArg (fun Z => rotate h.eigenvectorUnitary Z) he).trans (map_zero _)
      rw [hz0] at hm
      have g := congrArg (fun A : Op ι => A k k) hm
      apply Complex.ofReal_injective
      simpa [realDiag] using g.symm
    rw [adCalc,ite_eq_left he,map_smul,hz,hz,sub_zero]
    rfl
  · let U := h.eigenvectorUnitary
    have e : adCalc H f V = (U : Op ι) * (Matrix.of fun a b =>
        f (h.eigenvalues a - h.eigenvalues b) * rotate U V a b) * (U : Op ι)ᴴ := by
      rw [adCalc,ite_eq_right he,dite_eq_left h,rotate,Unitary.conjStarAlgAut_star_apply,
        Matrix.star_eq_conjTranspose]
    rw [e,undo_rotate]
    rfl

end TwoD.B
