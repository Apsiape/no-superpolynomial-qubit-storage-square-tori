import LaneB.VisibleFlow
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J : ℝ} {τ : Type} [Fintype τ]

theorem outer_distortion_sum {s : τ → Finset (Torus L)} {V : τ → Alg e}
    (hs : ∀ i, (s i).Nonempty) (hv : ∀ i, Supported e (s i) (V i))
    {h : Interaction e} (hh : Sheet d₀ r J z h) {π : Alg e →L[ℂ] Op ι} (hπ : Visible π) {D : Op ι} (hd : IsUnit D)
    {B k g T t : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ k) (hg : 0 ≤ g)
    (hp : ∀ i, Observes (s i) (observe π D) B k) {j : τ → ℕ}
    (hj : ∀ i, ∀ X, Supported e (ballOn (s i) (j i)) X → Commute (π X) D)
    (ht : |t| ≤ |T|) :
    ‖deviation π D (evolve (energy h) (∑ i, V i) t)‖ ≤
      tailRate d₀ r J z (B+1) k g T * rootBudget s V j g := by
  have he := observed_sum j hs hv hh (by positivity : 0 ≤ B+1) hk hg
    (fun i => deviation_balls hπ hk (hp i)) ht
  have he' : deviation π D (trimmed s V j (energy h) t) = 0 := by
    rw [trimmed,map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [deviation_apply,distortion_apply,similarity_fixed hd (hj i _ (trunc_supported _ _ _)),sub_self]
  rwa [map_sub,he',sub_zero] at he

theorem outer_near_estimate {s : τ → Finset (Torus L)} {V : τ → Alg e}
    (hs : ∀ i, (s i).Nonempty) (hv : ∀ i, Supported e (s i) (V i))
    {h : Interaction e} (hh : Sheet d₀ r J z h) {π : Alg e →L[ℂ] Op ι} (hπ : Visible π) {D : Op ι} {K : Alg e} (hd : IsUnit D)
    (hm : K.IsHermitian) (he : K - energy h = ∑ i, V i)
    {B k g t c : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ k) (hg : 0 ≤ g)
    (hp : ∀ i, Observes (s i) (observe π D) B k) {j : τ → ℕ}
    (hj : ∀ i, ∀ X, Supported e (ballOn (s i) (j i)) X → Commute (π X) D)
    (hc : tailRate d₀ r J z (B+1) k g t * rootBudget s V j g ≤ c) :
    ‖deviation π D (echo (energy h) K t)‖ ≤ Real.exp (c*|t|)-1 ∧
    ‖observe π D (echo (energy h) K t)‖ ≤ Real.exp (c*|t|) := by
  have hn := rootBudget_nn s V j g
  have h0 : 0 ≤ c := le_trans (by unfold tailRate; positivity) hc
  refine visible_compare hπ (energy_hermitian h) hm hd h0 ?_
  intro u hu
  rw [he]
  exact (outer_distortion_sum hs hv hh hπ hd hb hk hg hp hj (t := -u) (T := t)
    (by rw [abs_neg]; exact abs_uIcc hu)).trans hc

theorem outer_near_linear {s : τ → Finset (Torus L)} {V : τ → Alg e}
    (hs : ∀ i, (s i).Nonempty) (hv : ∀ i, Supported e (s i) (V i))
    {h : Interaction e} (hh : Sheet d₀ r J z h) {π : Alg e →L[ℂ] Op ι} (hπ : Visible π) {D : Op ι} {K : Alg e} (hd : IsUnit D)
    (hm : K.IsHermitian) (he : K - energy h = ∑ i, V i)
    {B k g t c : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ k) (hg : 0 ≤ g)
    (hp : ∀ i, Observes (s i) (observe π D) B k) {j : τ → ℕ}
    (hj : ∀ i, ∀ X, Supported e (ballOn (s i) (j i)) X → Commute (π X) D)
    (hc : tailRate d₀ r J z (B+1) k g t * rootBudget s V j g ≤ c)
    (ht : c*|t| ≤ 1) :
    ‖deviation π D (echo (energy h) K t)‖ ≤ Real.exp 1 * c * |t| := by
  have hn := rootBudget_nn s V j g
  have h0 : 0 ≤ c := le_trans (by unfold tailRate; positivity) hc
  rw [mul_assoc]
  exact (outer_near_estimate hs hv hh hπ hd hm he hb hk hg hp hj hc).1.trans (exp_small (by positivity) ht)



end TwoD.B
