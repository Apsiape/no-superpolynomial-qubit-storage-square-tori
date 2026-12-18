import LaneB.NearUnitary
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem similarity_unitary_inv {D U : Op ι} (hd : IsUnit D) (hu : U ∈ unitary (Op ι)) :
    (similarity D U)⁻¹ = similarity D Uᴴ := by
  apply Matrix.inv_eq_left_inv
  rw [← similarity_mul hd,show Uᴴ*U=1 from hu.1,similarity_one hd]

def RegionBound (D : Alg d) (u : Finset S) (R : ℝ) : Prop :=
  ∀ X : Alg d, X ∈ unitary (Alg d) → Supported d u X → ‖similarity D X‖ ≤ R

theorem region_pair {D : Alg d} (hd : IsUnit D) {u : Finset S} {R : ℝ}
    (hr : RegionBound D u R) {U : Alg d} (hu : U ∈ unitary (Alg d)) (hs : Supported d u U) :
    ‖similarity D U‖ ≤ R ∧ ‖(similarity D U)⁻¹‖ ≤ R := by
  rw [similarity_unitary_inv hd hu]
  have hu' : Uᴴ ∈ unitary (Alg d) := by
    rw [← Matrix.star_eq_conjTranspose]
    exact ⟨by rw [star_star]; exact hu.2,by rw [star_star]; exact hu.1⟩
  exact ⟨hr U hu hs,hr _ hu' (supported_adjoint hs)⟩

variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J : ℝ} {τ : Type} [Fintype τ]

theorem retained_norm {s : τ → Finset (Torus L)} {V : τ → Alg e}
    (hs : ∀ i, (s i).Nonempty) (hv : ∀ i, Supported e (s i) (V i))
    (hm : ∀ i, (V i).IsHermitian) {h : Interaction e} (hh : Sheet d₀ r J z h)
    {D K : Alg e} (hd : IsUnit D) (he : K - energy h = ∑ i, V i)
    {B k g T c R : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ k) (hg : 0 ≤ g)
    (hp : ∀ i, OnBalls (s i) (similarity D) B k) {j : τ → ℕ}
    {u : Finset (Torus L)} (hu : ∀ i, ballOn (s i) (j i) ⊆ u)
    (hr : RegionBound D u R)
    (hc : tailRate d₀ r J z B k g T * rootBudget s V j g ≤ c) :
    ‖similarity D (echo (energy h) K T)‖ ≤ R * Real.exp (R*c*R*|T|) := by
  have hn := rootBudget_nn s V j g
  have h0 : 0 ≤ c := le_trans (by unfold tailRate; positivity) hc
  rw [echo_flow]
  refine conjugated_compare (trim_cont s V j (energy h)) (echo_cont _ _) hd h0 ?_ ?_
  · intro t _
    exact region_pair hd hr (trim_unitary s hm j (energy_hermitian h) t) (trim_support V hu _ _)
  · exact fun t ht => (trimmed_error hs hv hh he hb hk hg hp j t ht).trans hc

theorem split_echo {D A B K : Op ι} (hd : IsUnit D) {t r c : ℝ}
    (h1 : ‖similarity D (echo A B t)‖ ≤ Real.exp r)
    (h2 : ‖similarity D (echo B K t)‖ ≤ Real.exp c) :
    ‖similarity D (echo A K t)‖ ≤ Real.exp (r+c) := by
  rw [← echo_trans A B K,similarity_mul hd,Real.exp_add]
  exact (norm_mul_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le)

end TwoD.B
