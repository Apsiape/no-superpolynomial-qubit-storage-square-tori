import LaneA.Wave
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 140000


open Real

def precision : Convention → ℝ
  | .linewidth a _ => 1 / (4*a)
  | .frequency s .. => s^2

def offset (z : ℝ) : Convention → ℝ
  | .linewidth .. => z
  | .frequency .. => 0

def center (β z : ℝ) : Convention → ℝ
  | .linewidth .. => 0
  | .frequency s .. => z + β*s^2/2

def prefactor (β z : ℝ) : Convention → ℂ
  | .linewidth .. => 1
  | .frequency s _ d _ p => d * ↑(√(gamma β s z p)) * ↑(exp (β*z/4 + β^2*s^2/16))

def amplitude (c : Convention) (β z : ℝ) := prefactor β z c / ↑(radius (precision c))

theorem precision_pos (c : Convention) : 0 < precision c := by
  cases c <;> simp only [precision] <;> positivity

theorem amplitude_ne (c : Convention) (β z : ℝ) : amplitude c β z ≠ 0 := by
  apply div_ne_zero _ (Complex.ofReal_ne_zero.mpr (radius_pos (precision_pos c)).ne')
  cases c with
  | linewidth => exact one_ne_zero
  | frequency s hs d hd p =>
    exact mul_ne_zero (mul_ne_zero hd (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (gamma_pos β s z p)).ne')) (Complex.ofReal_ne_zero.mpr (exp_pos _).ne')

theorem amplitude_cont (c : Convention) (β : ℝ) : Continuous (amplitude c β) := by
  have he : Continuous fun z => prefactor β z c := by
    cases c with
    | linewidth => exact continuous_const
    | frequency s hs d hd p =>
      have := gamma_cont β s p
      simp only [prefactor]; fun_prop
  exact he.div_const _

theorem center_cont (c : Convention) (β : ℝ) : Continuous fun z => center β z c := by
  cases c <;> simp only [center] <;> fun_prop

theorem offset_le {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) (c : Convention) :
    |offset z c| ≤ 1 := by cases c <;> simp [offset,abs_le.mpr hz]

theorem tilted_gauss (c : Convention) (β z u : ℝ) :
    tilted β z u c = prefactor β z c *
      ↑(exp (-((u-center β z c)^2)/(4*precision c))) *
      Complex.exp (Complex.I * offset z c * u) := by
  cases c with
  | linewidth a ha =>
    rw [tilted_line,prefactor,offset,center,precision,one_mul,sub_zero,Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
  | frequency s hs d hd p =>
    rw [tilted_freq,prefactor,offset,center,precision,Complex.ofReal_zero,mul_zero,zero_mul,
      Complex.exp_zero,mul_one,mul_assoc (d * ↑(√(gamma β s z p))),← Complex.ofReal_mul,← Real.exp_add]
    congr 3
    field_simp
    ring

theorem hat_spread [Nonempty ι] {H : Op ι} (hh : H.IsHermitian) (A : Op ι)
    (c : Convention) (β z t : ℝ) :
    turn H t (hat c β z H A) =
      amplitude c β z • spread H A (precision c) (t+offset z c) (center β z c) := by
  apply rotate_injective hh.eigenvectorUnitary
  ext i j
  rw [turn_eq hh,rotate_move hh,rotate_hat hh,map_smul,Matrix.smul_apply,
    smul_eq_mul,rotate_spread hh (precision_pos c),tilted_gauss,amplitude]
  have hn := Complex.ofReal_ne_zero.mpr (radius_pos (precision_pos c)).ne'
  rw [Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]
  field_simp

end TwoD.A

