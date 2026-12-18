import LaneB.Visible
import LaneB.Observed
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem visible_flow {π : Alg d →L[ℂ] Op ι} (hπ : Visible π)
    {H : ℝ → Alg d} (hh : Continuous H) (t : ℝ) : π (leftFlow H t) = leftFlow (π ∘ H) t := by
  apply left_from_deriv (f := π ∘ leftFlow H) (π.continuous.comp hh)
  · rw [Function.comp_apply,left_zero,hπ.1]
  · intro u
    rw [Function.comp_apply,Function.comp_apply,← hπ.2.1]
    exact (π.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt u (left_deriv hh u)

theorem visible_compare {π : Alg d →L[ℂ] Op ι} (hπ : Visible π) {A B : Alg d} {D : Op ι}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hd : IsUnit D)
    {t c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s ∈ Set.uIcc 0 t, ‖distortion D (π (evolve A (B-A) (-s)))‖ ≤ c) :
    ‖distortion D (π (echo A B t))‖ ≤ Real.exp (c*|t|)-1 ∧
    ‖similarity D (π (echo A B t))‖ ≤ Real.exp (c*|t|) := by
  have hh := π.continuous.comp (echo_cont A B)
  rw [distortion_apply,echo_flow,visible_flow hπ (echo_cont _ _),similar_flow hh hd]
  apply unitary_compare hh ((similarity D).continuous.comp hh) hc
  · intro s
    rw [← visible_flow hπ (echo_cont _ _),← echo_flow]
    exact visible_unit hπ (echo_unitary ha hb s)
  · intro s hs
    rw [Function.comp_apply,Function.comp_apply,echoGen,map_smul,similarity_apply,mul_smul_comm,
      smul_mul_assoc,← smul_sub,norm_smul,Complex.norm_I,one_mul]
    exact h s hs

def observe (π : Alg d →L[ℂ] Op ι) (D : Op ι) := (similarity D).comp (π.restrictScalars ℝ)
def deviation (π : Alg d →L[ℂ] Op ι) (D : Op ι) := (distortion D).comp (π.restrictScalars ℝ)

theorem observe_apply (π : Alg d →L[ℂ] Op ι) (D : Op ι) (X : Alg d) :
    observe π D X = similarity D (π X) := rfl

theorem deviation_apply (π : Alg d →L[ℂ] Op ι) (D : Op ι) (X : Alg d) :
    deviation π D X = distortion D (π X) := rfl

variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J : ℝ} {τ : Type} [Fintype τ]

theorem deviation_balls {π : Alg e →L[ℂ] Op ι} (hπ : Visible π)
    {s : Finset (Torus L)} {D : Op ι} {B k : ℝ} (hk : 0 ≤ k)
    (h : Observes s (observe π D) B k) : Observes s (deviation π D) (B+1) k := by
  intro n X hx
  rw [deviation_apply,distortion_apply,add_mul,one_mul,add_mul]
  apply (norm_sub_le _ _).trans
  exact add_le_add (h n X hx) ((hπ.2.2.2 X).trans
    (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by positivity))))


end TwoD.B
