import LaneD.Peak
import LaneA.Bare
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.A
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

open Real

def bareCenter (β z : ℝ) : Convention → ℝ
  | .linewidth a _ => -β/(8*a)
  | .frequency .. => z

def barePrefactor (β z : ℝ) : Convention → ℂ
  | .linewidth a _ => ↑(exp (β^2/(64*a)))
  | .frequency s _ d _ p => d * ↑(√(gamma β s z p))

def bareAmplitude (c : Convention) (β z : ℝ) := barePrefactor β z c / ↑(radius (precision c))

theorem bareAmplitude_ne (c : Convention) (β z : ℝ) : bareAmplitude c β z ≠ 0 := by
  apply div_ne_zero _ (Complex.ofReal_ne_zero.mpr (radius_pos (precision_pos c)).ne')
  cases c with
  | linewidth => exact Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  | frequency s hs d hd p =>
    exact mul_ne_zero hd (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (gamma_pos β s z p)).ne')

theorem bareAmplitude_cont (c : Convention) (β : ℝ) : Continuous (bareAmplitude c β) := by
  have he : Continuous fun z => barePrefactor β z c := by
    cases c with
    | linewidth => exact continuous_const
    | frequency s hs d hd p =>
      have := gamma_cont β s p
      simp only [barePrefactor]; fun_prop
  exact he.div_const _

theorem bareCenter_cont (c : Convention) (β : ℝ) : Continuous fun z => bareCenter β z c := by
  cases c <;> simp only [bareCenter] <;> fun_prop


theorem jump_gauss (c : Convention) (β z u : ℝ) :
    multiplier β z u c = barePrefactor β z c *
      ↑(exp (-((u-bareCenter β z c)^2)/(4*precision c))) *
      Complex.exp (Complex.I * offset z c * u) := by
  cases c with
  | linewidth a ha =>
    rw [multiplier,barePrefactor,offset,bareCenter,precision,← Complex.ofReal_mul,← Real.exp_add,
      Complex.ofReal_exp,← Complex.exp_add]
    congr 2
    apply congrArg Complex.ofReal
    field_simp
    ring
  | frequency s hs d hd p =>
    simp only [multiplier,barePrefactor,offset,bareCenter,precision,Complex.ofReal_zero,mul_zero,
      zero_mul,Complex.exp_zero,mul_one]

theorem jump_spread [Nonempty ι] {H : Op ι} (hh : H.IsHermitian) (A : Op ι)
    (c : Convention) (β z t : ℝ) :
    turn H t (jump c β z H A) =
      bareAmplitude c β z • spread H A (precision c) (t+offset z c) (bareCenter β z c) := by
  apply rotate_injective hh.eigenvectorUnitary
  ext i j
  rw [turn_eq hh,rotate_move hh,jump,rotate_calc hh,map_smul,Matrix.smul_apply,
    smul_eq_mul,rotate_spread hh (precision_pos c),jump_gauss,bareAmplitude]
  have hn := Complex.ofReal_ne_zero.mpr (radius_pos (precision_pos c)).ne'
  rw [Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]
  field_simp

def BareCalibration (c : Convention) (β R : ℝ) : Prop :=
  ∀ z ∈ window, ‖bareAmplitude c β z‖ ≤ R ∧ 1 ≤ R * ‖bareAmplitude c β z‖ ∧
    bareCenter β z c ∈ Icc (-R) R

theorem bare_calibrate (c : Convention) (β : ℝ) : ∃ R, 0 < R ∧ BareCalibration c β R := by
  have h := bareAmplitude_cont c β
  have hi : Continuous (fun z => (bareAmplitude c β z)⁻¹) := h.inv₀ (bareAmplitude_ne c β)
  have hc : IsCompact window := isCompact_Icc
  obtain ⟨a,ha⟩ := hc.exists_bound_of_continuousOn h.continuousOn
  obtain ⟨b,hb⟩ := hc.exists_bound_of_continuousOn hi.continuousOn
  obtain ⟨d,hd⟩ := hc.exists_bound_of_continuousOn (bareCenter_cont c β).continuousOn
  let R := max 1 (max a (max b d))
  have hr : 1 ≤ R := le_max_left .. 
  have hx : max a (max b d) ≤ R := le_max_right ..
  obtain ⟨hax,hbd⟩ := max_le_iff.mp hx
  obtain ⟨hbx,hdx⟩ := max_le_iff.mp hbd
  refine ⟨R,one_pos.trans_le hr,fun z hz => ⟨(ha z hz).trans hax,?_,?_⟩⟩
  · have h1 := (hb z hz).trans hbx
    rw [norm_inv,inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (bareAmplitude_ne c β z))] at h1
    exact h1
  · apply abs_le.mp
    rw [← Real.norm_eq_abs]
    exact (hd z hz).trans hdx


end TwoD.D
