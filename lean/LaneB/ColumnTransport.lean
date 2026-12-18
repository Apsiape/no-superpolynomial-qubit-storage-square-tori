import LaneB.BackTransport
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


def stackComm (κ : Type) [Fintype κ] [DecidableEq κ] (U : Op ι) :
    Op (ι × κ) →L[ℂ] ColumnMat ι κ :=
  stack.comp (ContinuousLinearMap.mul ℂ _ (liftR κ U) -
    (ContinuousLinearMap.mul ℂ _).flip (liftR κ U))

theorem stackComm_eq (U : Op ι) (C : Op (ι × κ)) :
    stackComm κ U C = stack (bracket (liftR κ U) C) := rfl

theorem smear_growth {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (M : E →L[ℂ] F) {f : ℝ → E} {K v y : ℝ} (hy : |y| ≤ 1/2)
    (hi : Integrable (fun t => lineK y t • f t))
    (h : ∀ t, ‖M (f t)‖ ≤ K*Real.exp (v*|t|)) :
    ‖M (smearAt y f)‖ ≤ K*momentCost y v := by
  rw [smearAt,← M.integral_comp_comm hi]
  have hg : Integrable (fun t : ℝ => ‖lineK y t‖ * Real.exp (v*|t|)) := cutKernel_moment hy v
  apply (norm_integral_le_of_norm_le (hg.const_mul K) ?_).trans_eq
  · rw [integral_const_mul]; rfl
  filter_upwards with t
  rw [map_smul,norm_smul,mul_left_comm K]
  exact mul_le_mul_of_nonneg_left (h t) (norm_nonneg _)

theorem smear_comm {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    {C : Op (ι × κ)} (hc : column C ≤ 1) (U : Op ι) {K v : ℝ}
    (h : ∀ t : ℝ, ∃ Y, Commute (liftR κ Y) C ∧
      ‖(echo A B t)ᴴ * U * echo A B t - Y‖ ≤ K * Real.exp (v*|t|)) :
    column (bracket (liftR κ U) (smearAt (1/2) (orbit A B C))) ≤
      2*K*momentCost (1/2) v := by
  have hy : |(1:ℝ)/2| ≤ 1/2 := by norm_num
  have hi := smear_int hy (orbit_cont A B C) (orbit_norm ha hb C)
  rw [column,← stackComm_eq]
  apply smear_growth (stackComm κ U) hy hi
  intro t
  obtain ⟨Y,hY,h1⟩ := h t
  rw [stackComm_eq,orbit,← echo_adj ha hb]
  have hq := echo_unitary ha hb t
  change column (bracket (liftR κ U) (revolve (echo A B t) C)) ≤ _
  rw [transport_comm hq,mul_assoc 2 K]
  exact (revolve_contraction hq _).trans
    ((column_comm hc hY).trans (mul_le_mul_of_nonneg_left h1 (by norm_num)))

variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J q : ℝ}

def commCost (d₀ : ℕ) (r J : ℝ) (z : ℕ) (q : ℝ) (j : ℕ) :=
  2*(2*(d₀:ℝ)^2 * Real.exp (-q*j))*momentCost (1/2) (doubleSpeed d₀ r J z q)

theorem column_site {h k : Interaction e} (hh : Sheet d₀ r J z h)
    (hk : Sheet d₀ r J z k) (hq : 0 ≤ q) (x : Torus L) (a b : Local e x) (j : ℕ)
    {C : Op (Config e × κ)} (hc : column C ≤ 1)
    (hs : ∀ Y, Supported e (ballOn {x} j) Y → Commute (liftR κ Y) C) :
    column (bracket (liftR κ (unitAt e x a b))
      (smearAt (1/2) (orbit (energy h) (energy k) C))) ≤ commCost d₀ r J z q j := by
  apply smear_comm (energy_hermitian _) (energy_hermitian _) hc
  exact fun t => ⟨_,hs _ (trunc_supported _ _ _),back_ball hh hk hq x a b j t⟩

theorem column_smear_size {A B : Op ι} (ha : A.IsHermitian) (hb : B.IsHermitian)
    {C : Op (ι × κ)} (hc : column C ≤ 1) :
    column (smearAt (1/2) (orbit A B C)) ≤ momentCost (1/2) 0 := by
  have hy : |(1:ℝ)/2| ≤ 1/2 := by norm_num
  have hi := smear_int hy (orbit_cont A B C) (orbit_norm ha hb C)
  rw [column,smearAt,← stack.integral_comp_comm hi]
  apply norm_integral_le_of_norm_le (cutKernel_moment hy 0)
  filter_upwards with t
  rw [map_smul,norm_smul,orbit,← echo_adj ha hb]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [zero_mul,Real.exp_zero]
  exact (revolve_contraction (echo_unitary ha hb t) C).trans hc


end TwoD.B
