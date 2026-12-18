import LaneA.Uniform
import LaneA.Letter
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000


open Real

def radius (a : ℝ) := Real.sqrt (Real.pi / a)

theorem radius_pos {a : ℝ} (ha : 0 < a) : 0 < radius a := by
  unfold radius; positivity

theorem radius_int (a : ℝ) : (∫ x : ℝ, exp (-a*x^2)) = radius a := integral_gaussian a

theorem wave_ft {a : ℝ} (ha : 0 < a) (w u : ℝ) :
    (∫ x, wave a w x * Complex.exp (Complex.I*x*u)) =
    (radius a:ℂ) * ↑(exp (-((u-w)^2)/(4*a))) := by
  have h := fourierIntegral_gaussian (b := (a:ℂ)) (by simpa) (↑(u-w))
  have e : ((Real.pi:ℂ) / a) ^ (1/2 : ℂ) = radius a := by
    rw [radius,← Complex.ofReal_div,Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
    norm_num
  rw [e] at h
  rw [Complex.ofReal_exp]
  push_cast at h ⊢
  rw [← h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [wave,← Complex.exp_add]
  ring_nf

def spread (H A : Op ι) (a t w : ℝ) : Op ι :=
  ∫ x, wave a w x • turn H (t+x) A

theorem spread_int [Nonempty ι] {H : Op ι} (hh : H.IsHermitian) {a : ℝ}
    (ha : 0 < a) (A : Op ι) (t w : ℝ) :
    Integrable (fun x => wave a w x • turn H (t+x) A) := by
  have h : Continuous (fun x => turn H (t+x) A) :=
    turn_cont hh (continuous_const.add continuous_id') continuous_const
  have hw : Continuous (wave a w) := by unfold wave;fun_prop
  refine ((integrable_exp_neg_mul_sq ha).mul_const ‖A‖).mono' (hw.smul h).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by rw [norm_smul,wave_norm,turn_norm hh]

theorem spread_norm [Nonempty ι] {H : Op ι} (hh : H.IsHermitian) (A : Op ι) (a t w : ℝ) :
    ‖spread H A a t w‖ ≤ radius a * ‖A‖ := by
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_smul,wave_norm,turn_norm hh,integral_mul_const,radius_int]
  exact le_rfl

def basisEntry (U : Matrix.unitaryGroup ι ℂ) (i j : ι) : Op ι →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => rotate U X i j
    map_add' := by intros;rw [map_add];rfl
    map_smul' := by intros;rw [map_smul];rfl
  }

theorem rotate_spread [Nonempty ι] {H : Op ι} (hh : H.IsHermitian) {a : ℝ}
    (ha : 0 < a) (A : Op ι) (t w : ℝ) (i j : ι) :
    let u := hh.eigenvalues i - hh.eigenvalues j
    rotate hh.eigenvectorUnitary (spread H A a t w) i j =
      ((radius a:ℂ)*↑(exp (-((u-w)^2)/(4*a)))) *
        (Complex.exp (Complex.I*t*u) * rotate hh.eigenvectorUnitary A i j) := by
  intro u
  change basisEntry hh.eigenvectorUnitary i j (spread H A a t w) = _
  rw [spread,← (basisEntry _ _ _).integral_comp_comm (spread_int hh ha A t w),
    ← wave_ft ha w u,← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [map_smul,smul_eq_mul]
  change wave a w x * rotate hh.eigenvectorUnitary (turn H (t+x) A) i j = _
  rw [turn_eq hh,rotate_move hh,Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]
  unfold u
  ring

end TwoD.A

