import LaneB.ShortBins
import LaneB.LongMerge
import LaneB.Window
import LaneB.FourReach
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J : ℝ} {τ : Type} [Fintype τ]

def speedPair (d₀ : ℕ) (r J : ℝ) (z : ℕ) (g k : ℝ) :=
  realSpeed d₀ r J z (g+k+1) + realSpeed d₀ r J z (g+0+1)

def shortCost (d₀ : ℕ) (B k C w : ℝ) :=
  Real.exp 1 * (echoCost d₀ (B+1) k C * Real.exp (-(w/2)))

theorem short_pruned {h : Interaction e} (hh : Sheet d₀ r J z h)
    {a c : Fin h.count → Bool} {I : Finset (Fin h.count)}
    (hi : ∀ i, a i ≠ c i → i ∈ I) (hs : ∀ i ∈ I, (h.supp i).Nonempty)
    {π : Alg e →L[ℂ] Op ι} (hπ : Visible π) {D : Op ι} (hd : IsUnit D)
    {B k g w t : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ k) (hg : 0 ≤ g)
    (hp : ∀ i ∈ I, Observes (h.supp i) (observe π D) B k)
    {b j : Fin h.count → ℕ} {n : ℕ} (hn : PerBin b I n)
    {u : Finset (Torus L)} (hu : ∀ i ∈ I, ballOn (h.supp i) (j i) ⊆ u)
    (hf : ∀ X, Supported e u X → Commute (π X) D)
    (hj : ∀ i ∈ I, w + b i ≤ g*j i)
    (hw : 8 * echoCost d₀ (B+1) k (binCost r J n) ≤ w)
    (ht : |t| ≤ w / (2*(speedPair d₀ r J z g k + 1))) :
    let Q := echo (energy (prune h a)) (energy (prune h c)) t
    let d := shortCost d₀ B k (binCost r J n) w
    ‖distortion D (π Q)‖ ≤ d*|t| ∧
    ∃ U ∈ unitary (Alg e), Supported e u U ∧ ‖Q-U‖ ≤ d*|t| :=
  short_bins (s := fun i : I => h.supp i) (fun i => hs i i.property)
    (fun i => cut_support h a c i) (fun i => cut_herm h a c i) (prune_sheet hh a) hπ hd
    (energy_hermitian _) (prune_diff h hi) hb hk hg (fun i => hp i i.property)
    (j := fun i => j i) (fun i => hu i i.property) hf (binCost_nn _ _ _)
    (prune_bin hh hn (Finset.Subset.refl _) a c) (fun i => hj i i.property) hw ht

set_option maxHeartbeats 850000 in
theorem window_four {h : Interaction e} (hh : Sheet d₀ r J z h)
    {a c : Fin h.count → Bool} {I : Finset (Fin h.count)}
    (hi : ∀ i, a i ≠ c i → i ∈ I) (hs : ∀ i ∈ I, (h.supp i).Nonempty)
    {π : Alg e →L[ℂ] Op ι} (hπ : Visible π) {D : Op ι} (hd : IsUnit D)
    {B k g w R F N M : ℝ} (hb : 0 < B) (hk : 0 ≤ k) (hg : 0 ≤ g)
    (hF : 0 ≤ F) (hN : 0 ≤ N)
    (hB : ∀ x : Torus L, ∀ j : ℕ, Admissible π D (ballOn {x} j) (B * Real.exp (k*j)))
    {b j : Fin h.count → ℕ} {n : ℕ} (hn : PerBin b I n)
    {u : Finset (Torus L)} (hu : ∀ i ∈ I, ballOn (h.supp i) (j i) ⊆ u)
    (hf : ∀ X, Supported e u X → Commute (π X) D)
    (hj : ∀ i ∈ I, w + 2*(b i:ℝ) ≤ g*j i)
    (hw : 8 * echoCost d₀ (ballCost B k r+1) (2*k) (binCost r J n) ≤ w)
    (hR : R ≤ w / (2*(speedPair d₀ r J z g (2*k) + 1)))
    (hM : realSpeed d₀ r J z (g+2*k+1) ≤ M)
    (hg' : 2*(baseLog B k F+(8*k)*N)+(realSpeed d₀ r J z (g+2*k+1)+M)+2 ≤ g*N)
    (hreach : ∀ t : ℝ, R ≤ |t| → ∃ x y p q : Torus L, ∀ i ∈ I, (b i:ℝ) ≤ M*(1+|t|) →
      h.supp i ⊆ fourAt x y p q ⌈F*(1+|t|)⌉₊) :
    let C := binCost r J n
    let B' := ballCost B k r
    let A := energy (prune h a)
    let K := energy (prune h c)
    let d := shortCost d₀ B' (2*k) C w
    let l := echoExponent d₀ B' (2*k) C (baseLog B k F) (8*k) N
    EchoWindow A K π D d R l ∧
      ∀ t : ℝ, |t| ≤ R → ∃ U ∈ unitary (Alg e), Supported e u U ∧ ‖echo A K t-U‖ ≤ d*|t| := by
  have hb' : 0 ≤ ballCost B k r := sq_nonneg _
  have hk' : 0 ≤ 2*k := by positivity
  have hp (i) (h' : i ∈ I) := ball_root hh hπ hd hb hB (hs i h')
  have hw' : 0 ≤ w := (mul_nonneg (by norm_num : (0:ℝ) ≤ 8)
    (budget_nn _ (by positivity) (binCost_nn _ _ _))).trans hw
  have hshort (t : ℝ) (ht : |t| ≤ R) := short_pruned hh hi hs hπ hd hb' hk' hg hp hn hu hf
    (fun i h' => by linarith [hj i h',Nat.cast_nonneg (α := ℝ) (b i)]) hw (ht.trans hR)
  refine ⟨⟨fun t ht => (hshort t ht).1,?_⟩,fun t ht => (hshort t ht).2⟩
  intro t ht
  obtain ⟨x,y,p,q,hxy⟩ := hreach t ht
  let m := ⌈F*(1+|t|)⌉₊+⌈N*(1+|t|)⌉₊
  refine long_pruned hh hi hs hπ hd hb' hk' hg hp hn
    (j := j) (fun i h' X hx => hf X (supported_mono (hu i h') hx))
    (fun i h' => by linarith [hj i h']) hM hg'
    (u := fourAt x y p q m) (fun i h' e' => expands_four (hxy i h' e')) ?_
  intro U hU hu'
  exact (admit_four hπ hd hb hB x y p q m (Finset.Subset.refl _) U hU hu').trans
    (four_cost hb hk hF hN (le_add_of_nonneg_right (abs_nonneg t)))


end TwoD.B
