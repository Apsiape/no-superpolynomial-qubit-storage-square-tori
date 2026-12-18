import LaneB.VisibleNear
import LaneB.Budget
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J : ℝ} {τ : Type} [Fintype τ]

theorem short_bins {s : τ → Finset (Torus L)} {V : τ → Alg e}
    (hs : ∀ i, (s i).Nonempty) (hv : ∀ i, Supported e (s i) (V i))
    (hm : ∀ i, (V i).IsHermitian) {h : Interaction e} (hh : Sheet d₀ r J z h)
    {π : Alg e →L[ℂ] Op ι} (hπ : Visible π) {D : Op ι} (hd : IsUnit D)
    {K : Alg e} (hk' : K.IsHermitian) (he : K - energy h = ∑ i, V i)
    {B k g C w t : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ k) (hg : 0 ≤ g)
    (hp : ∀ i, Observes (s i) (observe π D) B k) {j : τ → ℕ}
    {u : Finset (Torus L)} (hu : ∀ i, ballOn (s i) (j i) ⊆ u)
    (hf : ∀ X, Supported e u X → Commute (π X) D)
    {b : τ → ℕ} (hc : 0 ≤ C) (hbin : BinBound b (rootMass s V) C)
    (hj : ∀ i, w + b i ≤ g*j i)
    (hw : 8 * echoCost d₀ (B+1) k C ≤ w)
    (ht : |t| ≤ w / (2*(realSpeed d₀ r J z (g+k+1) + realSpeed d₀ r J z (g+0+1) + 1))) :
    let c := echoCost d₀ (B+1) k C * Real.exp (-(w/2))
    let a := Real.exp 1*c*|t|
    ‖distortion D (π (echo (energy h) K t))‖ ≤ a ∧
    ∃ U ∈ unitary (Alg e), Supported e u U ∧ ‖echo (energy h) K t-U‖ ≤ a := by
  intro c a
  let v := realSpeed d₀ r J z (g+k+1)
  let v' := realSpeed d₀ r J z (g+0+1)
  have hv0 : 0 ≤ v := abs_nonneg _
  have hv1 : 0 ≤ v' := abs_nonneg _
  have hn := budget_nn d₀ (k := k) (by positivity : 0 ≤ B+1) hc
  have hw' : 0 ≤ w := by linarith
  have h := rate_start (add_nonneg hv0 hv1) hw' ht
  have hsmall : c*|t| ≤ 1 := rate_small hn (by
    change (v+v')*|t|-w ≤ -(w/2) at h
    linarith [(le_div_iff₀ (by positivity : 0 < 2*(v+v'+1))).mp ht,mul_nonneg (add_nonneg hv0 hv1) (abs_nonneg t),abs_nonneg t]) hw
  constructor
  · exact outer_near_linear hs hv hh hπ hd hk' he hb hk hg hp
      (j := j) (fun i X hx => hf X (supported_mono (hu i) hx))
      (budget_rate hc hbin (fun i _ => hj i) (by positivity)
        (by change v*|t|-w ≤ _;nlinarith [mul_nonneg hv1 (abs_nonneg t)])) hsmall
  · have h0 : echoCost d₀ 1 0 C ≤ echoCost d₀ (B+1) k C := by
      unfold echoCost
      gcongr <;> linarith
    have h1 := budget_rate (d₀ := d₀) (k := 0) (t := t) (J := J) (r := r) (z := z)
      hc hbin (fun i _ => hj i) zero_le_one
      (show v'*|t|-w ≤ -(w/2) by nlinarith [mul_nonneg hv0 (abs_nonneg t)])
    obtain ⟨U,hU,hU',h2⟩ := near_unitary hs hv hm hh he hg hu
      (h1.trans (mul_le_mul_of_nonneg_right h0 (Real.exp_pos _).le))
    refine ⟨U,hU,hU',h2.trans ?_⟩
    unfold a
    rw [mul_assoc (Real.exp 1)]
    exact exp_small (mul_nonneg (mul_nonneg hn (Real.exp_pos _).le) (abs_nonneg _)) hsmall


end TwoD.B
