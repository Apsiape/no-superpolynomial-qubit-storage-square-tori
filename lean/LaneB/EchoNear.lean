import LaneB.EchoTail
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J : ℝ} {τ : Type} [Fintype τ]

theorem distortion_sum {s : τ → Finset (Torus L)} {V : τ → Alg e}
    (hs : ∀ i, (s i).Nonempty) (hv : ∀ i, Supported e (s i) (V i))
    {h : Interaction e} (hh : Sheet d₀ r J z h) {D : Alg e} (hd : IsUnit D)
    {B k g T t : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ k) (hg : 0 ≤ g)
    (hp : ∀ i, OnBalls (s i) (similarity D) B k) {j : τ → ℕ}
    (hj : ∀ i, ∀ X, Supported e (ballOn (s i) (j i)) X → Commute X D)
    (ht : |t| ≤ |T|) :
    ‖distortion D (evolve (energy h) (∑ i, V i) t)‖ ≤
      tailRate d₀ r J z (B+1) k g T * rootBudget s V j g := by
  have he := evolved_sum j hs hv hh (by positivity : 0 ≤ B+1) hk hg
    (fun i => distortion_cost hk (hp i)) ht
  have he' : distortion D (trimmed s V j (energy h) t) = 0 := by
    rw [trimmed,map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [distortion_apply,similarity_fixed hd (hj i _ (trunc_supported _ _ _)),sub_self]
  rwa [map_sub,he',sub_zero] at he

theorem near_estimate {s : τ → Finset (Torus L)} {V : τ → Alg e}
    (hs : ∀ i, (s i).Nonempty) (hv : ∀ i, Supported e (s i) (V i))
    {h : Interaction e} (hh : Sheet d₀ r J z h) {D K : Alg e} (hd : IsUnit D)
    (hm : K.IsHermitian) (he : K - energy h = ∑ i, V i)
    {B k g t c : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ k) (hg : 0 ≤ g)
    (hp : ∀ i, OnBalls (s i) (similarity D) B k) {j : τ → ℕ}
    (hj : ∀ i, ∀ X, Supported e (ballOn (s i) (j i)) X → Commute X D)
    (hc : tailRate d₀ r J z (B+1) k g t * rootBudget s V j g ≤ c) :
    ‖distortion D (echo (energy h) K t)‖ ≤ Real.exp (c*|t|)-1 ∧
    ‖similarity D (echo (energy h) K t)‖ ≤ Real.exp (c*|t|) := by
  have hn := rootBudget_nn s V j g
  have h0 : 0 ≤ c := le_trans (by unfold tailRate; positivity) hc
  refine echo_comparison (energy_hermitian h) hm hd h0 ?_
  intro u hu
  rw [he]
  exact (distortion_sum hs hv hh hd hb hk hg hp hj (t := -u) (T := t)
    (by rw [abs_neg]; exact abs_uIcc hu)).trans hc

theorem near_linear {s : τ → Finset (Torus L)} {V : τ → Alg e}
    (hs : ∀ i, (s i).Nonempty) (hv : ∀ i, Supported e (s i) (V i))
    {h : Interaction e} (hh : Sheet d₀ r J z h) {D K : Alg e} (hd : IsUnit D)
    (hm : K.IsHermitian) (he : K - energy h = ∑ i, V i)
    {B k g t c : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ k) (hg : 0 ≤ g)
    (hp : ∀ i, OnBalls (s i) (similarity D) B k) {j : τ → ℕ}
    (hj : ∀ i, ∀ X, Supported e (ballOn (s i) (j i)) X → Commute X D)
    (hc : tailRate d₀ r J z (B+1) k g t * rootBudget s V j g ≤ c)
    (ht : c*|t| ≤ 1) :
    ‖distortion D (echo (energy h) K t)‖ ≤ Real.exp 1 * c * |t| := by
  have hn := rootBudget_nn s V j g
  have h0 : 0 ≤ c := le_trans (by unfold tailRate; positivity) hc
  rw [mul_assoc]
  exact (near_estimate hs hv hh hd hm he hb hk hg hp hj hc).1.trans (exp_small (by positivity) ht)

end TwoD.B
