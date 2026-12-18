import LaneB.VisibleFar
import LaneB.CountBins
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J : ℝ} {τ : Type} [Fintype τ]

theorem distant_bins {s : τ → Finset (Torus L)} {V : τ → Alg e}
    (hs : ∀ i, (s i).Nonempty) (hv : ∀ i, Supported e (s i) (V i))
    {h : Interaction e} (hh : Sheet d₀ r J z h)
    {π : Alg e →L[ℂ] Op ι} (hπ : Visible π) {D : Op ι} (hd : IsUnit D)
    {K : Alg e} (hk' : K.IsHermitian) (he : K - energy h = ∑ i, V i)
    {B k g C M t : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ k) (hg : 0 ≤ g)
    (hp : ∀ i, Observes (s i) (observe π D) B k) {j : τ → ℕ}
    (hf : ∀ i, ∀ X, Supported e (ballOn (s i) (j i)) X → Commute (π X) D)
    {b : τ → ℕ} (hc : 0 ≤ C) (hbin : BinBound b (rootMass s V) C)
    (hj : ∀ i, 2*(b i : ℝ) ≤ g*j i)
    (hM : realSpeed d₀ r J z (g+k+1) ≤ M) (hfar : ∀ i, M*(1+|t|) ≤ b i) :
    ‖similarity D (π (echo (energy h) K t))‖ ≤ Real.exp (echoCost d₀ (B+1) k C * |t|) := by
  let v := realSpeed d₀ r J z (g+k+1)
  have hv' : 0 ≤ v := abs_nonneg _
  have hj' (i) (_ : V i ≠ 0) : v*|t| + (b i:ℝ) ≤ g*j i := by
    change v ≤ M at hM
    nlinarith [hfar i,hj i,mul_le_mul_of_nonneg_right hM (abs_nonneg t)]
  have h := budget_rate (d₀ := d₀) (k := k) (t := t) (J := J) (r := r) (z := z)
    hc hbin hj' (by positivity : 0 ≤ B+1) (sub_nonpos.mpr le_rfl)
  rw [Real.exp_zero,mul_one] at h
  exact (outer_near_estimate hs hv hh hπ hd hk' he hb hk hg hp hf h).2

theorem close_bins {s : τ → Finset (Torus L)} {V : τ → Alg e}
    (hs : ∀ i, (s i).Nonempty) (hv : ∀ i, Supported e (s i) (V i))
    (hm : ∀ i, (V i).IsHermitian) {h : Interaction e} (hh : Sheet d₀ r J z h)
    {π : Alg e →L[ℂ] Op ι} (hπ : Visible π) {D : Op ι} (hd : IsUnit D)
    {K : Alg e} (he : K - energy h = ∑ i, V i)
    {B k g C M N P q t : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ k) (hg : 0 ≤ g)
    (hp : ∀ i, Observes (s i) (observe π D) B k)
    {u : Finset (Torus L)} (hu : ∀ i, ballOn (s i) ⌈N*(1+|t|)⌉₊ ⊆ u)
    (hr : Admissible π D u (Real.exp ((P+q*N)*(1+|t|))))
    {b : τ → ℕ} (hc : 0 ≤ C) (hbin : BinBound b (rootMass s V) C)
    (hnear : ∀ i, (b i:ℝ) ≤ M*(1+|t|))
    (hN : 2*(P+q*N)+(realSpeed d₀ r J z (g+k+1)+M)+2 ≤ g*N) :
    ‖similarity D (π (echo (energy h) K t))‖ ≤
      Real.exp ((P+q*N+echoCost d₀ B k C)*(1+|t|)) := by
  let T := 1+|t|
  let v := realSpeed d₀ r J z (g+k+1)
  have hv' : 0 ≤ v := abs_nonneg _
  have hj (i) (_ : V i ≠ 0) : g*N*T-M*T + b i ≤ g*↑⌈N*T⌉₊ := by
    rw [mul_assoc g N]
    exact le_trans (by linarith [show (b i:ℝ) ≤ M*T from hnear i] :
      g*(N*T)-M*T+b i ≤ g*(N*T)) (mul_le_mul_of_nonneg_left (Nat.le_ceil _) hg)
  have hz : v*|t| - (g*N*T-M*T) ≤ (v+M)*T-g*N*T := by unfold T;linarith
  have h := budget_rate (d₀ := d₀) (k := k) (t := t) (J := J) (r := r) (z := z)
    hc hbin hj hb hz
  have hn := budget_nn d₀ (k := k) hb hc
  have hT : 1 ≤ T := le_add_of_nonneg_right (abs_nonneg _)
  have h' := h.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hn hT) (Real.exp_pos _).le)
  exact (outer_retained hs hv hm hh hπ hd he hb hk hg hp hu hr h').trans
    (absorb_echo hn hN)


end TwoD.B
