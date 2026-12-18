import LaneA.Bare
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.A
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000


open Real

def heat (t : ℝ) := exp (-(1/2)*t^2)

theorem heat_int : Integrable heat := integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2)
theorem heat_pos (t : ℝ) : 0 < heat t := exp_pos _
theorem heat_total : (∫ t, heat t) = radius (1/2) := radius_int _

theorem smooth_eq (H X : Op ι) :
    smooth H X = (radius (1/2))⁻¹ • ∫ t, heat t • turn H t X := by
  simp only [smooth,radius,heat,show π/(1/2) = 2*π by ring,
    show ∀ t : ℝ, -t^2/2 = -(1/2)*t^2 by intro t;ring]

theorem heat_spread (H X : Op ι) :
    smooth H X = (radius (1/2))⁻¹ • spread H X (1/2) 0 0 := by
  rw [smooth_eq,spread]
  have hw (x : ℝ) : wave (1/2) 0 x = ↑(heat x) := by
    simp only [wave,heat,Complex.ofReal_exp,Complex.ofReal_zero,mul_zero,zero_mul,sub_zero]
    push_cast
    rfl
  simp only [zero_add,hw,Complex.coe_smul]

theorem heat_kick [Nonempty ι] {H : Op ι} (hh : H.IsHermitian) (X : Op ι) (v : ℝ) :
    kick H v (smooth H X) =
      exp (v^2/2) • ((radius (1/2))⁻¹ • spread H X (1/2) 0 v) := by
  have hp : 0 < (1:ℝ)/2 := by norm_num
  apply rotate_injective hh.eigenvectorUnitary
  ext i j
  rw [← move_real,heat_spread,rotate_move hh]
  simp only [← Complex.coe_smul,map_smul,Matrix.smul_apply,smul_eq_mul,rotate_spread hh hp]
  let u := hh.eigenvalues i - hh.eigenvalues j
  have he : (v:ℂ)*u = (↑(v*u):ℂ) := by push_cast;rfl
  rw [he,← Complex.ofReal_exp]
  have hx : exp (v*u) * exp (-((u-0)^2)/(4*(1/2))) =
      exp (v^2/2) * exp (-((u-v)^2)/(4*(1/2))) := by
    rw [← Real.exp_add,← Real.exp_add]
    ring_nf
  have he' := congrArg Complex.ofReal hx
  rw [Complex.ofReal_mul,Complex.ofReal_mul] at he'
  unfold u at *
  simp only [Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,one_mul]
  linear_combination (norm := ring)
    ((↑((radius (1/2))⁻¹):ℂ) * ↑(radius (1/2)) * rotate hh.eigenvectorUnitary X i j) * he'

theorem smooth_bound (H X : Op ι) (v : ℝ) (hh : H.IsHermitian) :
    ‖kick H v (smooth H X)‖ ≤ exp (v^2/2)*‖X‖ := by
  cases isEmpty_or_nonempty ι with
  | inl h => rw [Subsingleton.elim (kick H _ _) 0,norm_zero]; positivity
  | inr h =>
    rw [heat_kick hh,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (exp_pos _),abs_of_pos (inv_pos.mpr (radius_pos (by norm_num : (0:ℝ)<1/2)))]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [inv_mul_le_iff₀ (radius_pos (by norm_num : (0:ℝ)<1/2))]
    exact spread_norm hh _ _ _ _


theorem heat_turn_int [Nonempty ι] {H : Op ι} (hh : H.IsHermitian) (A : Op ι) :
    Integrable (fun t => heat t • turn H t A) := by
  have ht : Continuous (fun t => turn H t A) := turn_cont hh continuous_id' continuous_const
  have hc : Continuous heat := by unfold heat;fun_prop
  apply (heat_int.mul_const ‖A‖).mono' (hc.smul ht).aestronglyMeasurable
  refine Eventually.of_forall fun t => ?_
  change ‖heat t • turn H t A‖ ≤ heat t * ‖A‖
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (heat_pos _),turn_norm hh]

theorem turn_lin {H : Op ι} (hh : H.IsHermitian) (t : ℝ) :
    ∃ f : Op ι →ₗ[ℂ] Op ι, turn H t = ⇑f :=
  ⟨calcLin hh (fun w => Complex.exp (Complex.I*t*w)),rfl⟩

def heatMap [Nonempty ι] {H : Op ι} (hh : H.IsHermitian) : Op ι →ₗ[ℂ] Op ι where
  toFun := smooth H
  map_add' := by
    intro A B
    have he (t : ℝ) : turn H t (A+B) = turn H t A + turn H t B :=
      calc_add hh (fun w => Complex.exp (Complex.I*t*w)) _ _
    simp only [smooth_eq,he,smul_add]
    rw [integral_add (heat_turn_int hh A) (heat_turn_int hh B),smul_add]
  map_smul' := by
    intro c A
    have he (t : ℝ) : heat t • turn H t (c • A) = c • (heat t • turn H t A) := by
      rw [turn,calc_smul hh,smul_comm];rfl
    simp only [smooth_eq,he,RingHom.id_apply,integral_smul]
    rw [smul_comm]

theorem through_heat [Nonempty ι] {H : Op ι} (hh : H.IsHermitian)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [CompleteSpace E] (L : Op ι →L[ℂ] E) (A : Op ι) :
    L (smooth H A) = (radius (1/2))⁻¹ • ∫ t, heat t • L (turn H t A) := by
  let R := L.restrictScalars ℝ
  change R (smooth H A) = _
  rw [smooth_eq,map_smul,← R.integral_comp_comm (heat_turn_int hh A)]
  simp only [map_smul]
  rfl


end TwoD.A
