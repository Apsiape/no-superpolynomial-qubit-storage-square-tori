import LaneB.Shift
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

def momentCost (y v : ℝ) := ∫ t : ℝ, ‖lineK y t‖ * Real.exp (v*|t|)

theorem momentCost_nn (y v : ℝ) : 0 ≤ momentCost y v := integral_nonneg fun _ => by positivity

def smearError (y ε B v q R : ℝ) :=
  ε * momentCost y 0 + B * Real.exp (-q*R) * momentCost y (v+q)

theorem smearError_nn {y ε B v q R : ℝ} (he : 0 ≤ ε) (hb : 0 ≤ B) :
    0 ≤ smearError y ε B v q R :=
  add_nonneg (mul_nonneg he (momentCost_nn _ _))
    (mul_nonneg (mul_nonneg hb (Real.exp_pos _).le) (momentCost_nn _ _))

theorem smear_bound {y ε B v q R : ℝ} (hy : |y| ≤ 1/2)
    (he : 0 ≤ ε) (hb : 0 ≤ B) (hq : 0 ≤ q) (M : E →L[ℂ] F)
    {f : ℝ → E} {Y : F} (hi : Integrable (fun t : ℝ => lineK y t • f t))
    (hs : ∀ t, |t| ≤ R → ‖M (f t)-Y‖ ≤ ε)
    (hl : ∀ t, R ≤ |t| → ‖M (f t)-Y‖ ≤ B * Real.exp (v*|t|)) :
    ‖M (smearAt y f)-Y‖ ≤ smearError y ε B v q R := by
  have h1 : (∫ t, lineK y t • Y) = Y := by rw [integral_smul_const,lineK_mass hy,one_smul]
  have h2 : M (smearAt y f)-Y = ∫ t, lineK y t • (M (f t)-Y) := by
    rw [smearAt,← M.integral_comp_comm hi]
    have hi' := (M.integrable_comp hi)
    simp_rw [map_smul] at hi' ⊢
    simp_rw [smul_sub]
    rw [integral_sub hi' ((lineK_integrable hy).smul_const Y),h1]
  have hg (u : ℝ) : Integrable (fun t : ℝ => ‖lineK y t‖ * Real.exp (u*|t|)) :=
    cutKernel_moment hy u
  rw [h2]
  apply (norm_integral_le_of_norm_le
    (((hg 0).const_mul ε).add ((hg (v+q)).const_mul (B*Real.exp (-q*R)))) ?_).trans_eq
  · simp only [Pi.add_apply]
    rw [integral_add ((hg 0).const_mul ε) ((hg (v+q)).const_mul (B*Real.exp (-q*R))),
        integral_const_mul,integral_const_mul]
    rfl
  filter_upwards with t
  rw [Pi.add_apply,norm_smul,zero_mul,Real.exp_zero,mul_one,mul_comm ε,mul_left_comm (B * _) ‖lineK y t‖,
    ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rcases le_total |t| R with ht|ht
  · exact (hs _ ht).trans (le_add_of_nonneg_right (by positivity))
  · apply (hl _ ht).trans
    apply le_add_of_nonneg_of_le he
    rw [mul_assoc B,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hb
    exact Real.exp_le_exp.mpr (by nlinarith)

end TwoD.B
