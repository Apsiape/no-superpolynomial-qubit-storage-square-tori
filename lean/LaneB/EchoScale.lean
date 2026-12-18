import LaneB.EchoFar
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem fast_choice (P k : ℝ) (hk : 0 ≤ k) :
    ∃ g : ℝ, 0 < g ∧ ∀ v : ℝ, ∃ M : ℝ, 0 < M ∧ 2*(P+k*M)+v+2 ≤ g*M := by
  refine ⟨2*k+1,by positivity,fun v => ⟨|2*P+v+2|+1,by positivity,?_⟩⟩
  linarith [le_abs_self (2*P+v+2)]

theorem absorb_echo {P k v M g t C : ℝ} (hc : 0 ≤ C) (hm : 2*(P+k*M)+v+2 ≤ g*M) :
    let T := 1+|t|
    let R := Real.exp ((P+k*M)*T)
    let c := C * T * Real.exp (v*T - g*M*T)
    R * Real.exp (R*c*R*|t|) ≤ Real.exp ((P+k*M+C)*T) := by
  intro T R c
  have hT : 1 ≤ T := le_add_of_nonneg_right (abs_nonneg _)
  have hT' : 0 ≤ T := by linarith
  have h1 : |t| ≤ Real.exp T := by
    have he := Real.add_one_le_exp T
    unfold T at *
    linarith
  have h2 : R*c*R*|t| ≤ C*T := by
    apply (mul_le_mul_of_nonneg_left h1 (by unfold R c; positivity : 0 ≤ R*c*R)).trans
    have e : R*c*R*Real.exp T = C*T*
        Real.exp ((P+k*M)*T+(v*T-g*M*T)+(P+k*M)*T+T) := by
      unfold c R
      conv_rhs => rw [Real.exp_add,Real.exp_add,Real.exp_add]
      ring
    rw [e]
    apply mul_le_of_le_one_right (by positivity)
    rw [Real.exp_le_one_iff]
    nlinarith [mul_le_mul_of_nonneg_right hm hT']
  unfold R
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith

theorem band_log {A B D : Op ι} {t r c : ℝ}
    (h : ‖similarity D (echo A B t)‖ ≤ Real.exp (r*(1+|t|)))
    (hr : r ≤ c) (hn : 0 < ‖similarity D (echo A B t)‖) :
    Real.log ‖similarity D (echo A B t)‖ ≤ c*(1+|t|) :=
  (Real.log_le_iff_le_exp hn).mpr (h.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hr (by positivity))))

end TwoD.B
