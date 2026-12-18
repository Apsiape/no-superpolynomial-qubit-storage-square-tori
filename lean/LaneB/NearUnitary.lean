import LaneB.Trim
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J : ℝ} {τ : Type} [Fintype τ]

theorem trimmed_error {s : τ → Finset (Torus L)} {V : τ → Alg e}
    (hs : ∀ i, (s i).Nonempty) (hv : ∀ i, Supported e (s i) (V i))
    {h : Interaction e} (hh : Sheet d₀ r J z h) {D K : Alg e} (he : K - energy h = ∑ i, V i)
    {B k g T : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ k) (hg : 0 ≤ g)
    (hp : ∀ i, OnBalls (s i) (similarity D) B k) (j : τ → ℕ) (t : ℝ) (ht : t ∈ Set.uIcc 0 T) :
    ‖similarity D (echoGen (energy h) K t - trimGen s V j (energy h) t)‖ ≤
      tailRate d₀ r J z B k g T * rootBudget s V j g := by
  rw [echoGen,he,trimGen,← smul_sub,similarity_apply,mul_smul_comm,smul_mul_assoc,norm_smul,
    Complex.norm_I,one_mul]
  have h1 := evolved_sum j hs hv hh hb hk hg hp (t := -t) (T := T) (by rw [abs_neg]; exact abs_uIcc ht)
  rw [similarity_apply] at h1
  exact h1

theorem similarity_id (X : Op ι) : similarity 1 X = X := by simp [similarity_apply]

theorem near_unitary {s : τ → Finset (Torus L)} {V : τ → Alg e}
    (hs : ∀ i, (s i).Nonempty) (hv : ∀ i, Supported e (s i) (V i))
    (hm : ∀ i, (V i).IsHermitian) {h : Interaction e} (hh : Sheet d₀ r J z h)
    {K : Alg e} (he : K - energy h = ∑ i, V i) {g T c : ℝ} (hg : 0 ≤ g)
    {j : τ → ℕ} {u : Finset (Torus L)} (hu : ∀ i, ballOn (s i) (j i) ⊆ u)
    (hc : tailRate d₀ r J z 1 0 g T * rootBudget s V j g ≤ c) :
    ∃ U : Alg e, U ∈ unitary (Alg e) ∧ Supported e u U ∧
      ‖echo (energy h) K T - U‖ ≤ Real.exp (c*|T|)-1 := by
  have hn := rootBudget_nn s V j g
  have h0 : 0 ≤ c := le_trans (by unfold tailRate; positivity) hc
  have hp (i) : OnBalls (s i) (similarity (1 : Alg e)) 1 0 := by
    intro n X _
    simp [similarity_id]
  have hd (t) (ht : t ∈ Set.uIcc 0 T) :
      ‖echoGen (energy h) K t - trimGen s V j (energy h) t‖ ≤ c := by
    rw [← similarity_id (echoGen _ _ _ - _)]
    exact (trimmed_error hs hv hh he zero_le_one le_rfl hg hp j t ht).trans hc
  refine ⟨_,trim_unitary s hm j (energy_hermitian h) T,trim_support V hu _ _,?_⟩
  rw [echo_flow]
  exact (unitary_compare (trim_cont _ _ _ _) (echo_cont _ _) h0
    (trim_unitary s hm j (energy_hermitian h)) hd).1

end TwoD.B
