import LaneB.VisibleNear
import LaneB.Cover
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J : ℝ} {τ : Type} [Fintype τ]

theorem outer_region_pair {π : Alg e →L[ℂ] Op ι} (hπ : Visible π)
    {D : Op ι} (hd : IsUnit D) {u : Finset (Torus L)} {R : ℝ}
    (hr : Admissible π D u R) {U : Alg e} (hu : U ∈ unitary (Alg e)) (hs : Supported e u U) :
    ‖similarity D (π U)‖ ≤ R ∧ ‖(similarity D (π U))⁻¹‖ ≤ R := by
  rw [similarity_unitary_inv hd (visible_unit hπ hu),← hπ.2.2.1]
  have hu' : Uᴴ ∈ unitary (Alg e) := by
    rw [← Matrix.star_eq_conjTranspose]
    exact ⟨by rw [star_star]; exact hu.2,by rw [star_star]; exact hu.1⟩
  exact ⟨hr U hu hs,hr _ hu' (supported_adjoint hs)⟩

theorem outer_retained {s : τ → Finset (Torus L)} {V : τ → Alg e}
    (hs : ∀ i, (s i).Nonempty) (hv : ∀ i, Supported e (s i) (V i))
    (hm : ∀ i, (V i).IsHermitian) {h : Interaction e} (hh : Sheet d₀ r J z h)
    {π : Alg e →L[ℂ] Op ι} (hπ : Visible π) {D : Op ι} {K : Alg e} (hd : IsUnit D) (he : K - energy h = ∑ i, V i)
    {B k g T c R : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ k) (hg : 0 ≤ g)
    (hp : ∀ i, Observes (s i) (observe π D) B k) {j : τ → ℕ}
    {u : Finset (Torus L)} (hu : ∀ i, ballOn (s i) (j i) ⊆ u)
    (hr : Admissible π D u R)
    (hc : tailRate d₀ r J z B k g T * rootBudget s V j g ≤ c) :
    ‖similarity D (π (echo (energy h) K T))‖ ≤ R * Real.exp (R*c*R*|T|) := by
  have hn := rootBudget_nn s V j g
  have h0 : 0 ≤ c := le_trans (by unfold tailRate; positivity) hc
  rw [echo_flow,visible_flow hπ (echo_cont _ _)]
  have ht := trim_cont s V j (energy h)
  refine conjugated_compare (π.continuous.comp ht) (π.continuous.comp (echo_cont _ _)) hd h0 ?_ ?_
  · intro t _
    rw [← visible_flow hπ ht]
    exact outer_region_pair hπ hd hr (trim_unitary s hm j (energy_hermitian h) t) (trim_support V hu _ _)
  · intro t h'
    rw [Function.comp_apply,Function.comp_apply,← map_sub,echoGen,he,trimGen,← smul_sub,
      map_smul,similarity_apply,mul_smul_comm,smul_mul_assoc,norm_smul,Complex.norm_I,one_mul]
    exact (observed_sum j hs hv hh hb hk hg hp (t := -t) (T := T)
      (by rw [abs_neg]; exact abs_uIcc h')).trans hc


end TwoD.B
