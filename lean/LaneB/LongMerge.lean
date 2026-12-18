import LaneB.LongBins
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J : ℝ} {τ : Type} [Fintype τ]

def echoExponent (d₀ : ℕ) (B k C P q N : ℝ) :=
  echoCost d₀ (B+1) k C + (P+q*N+echoCost d₀ B k C)

set_option maxHeartbeats 800000 in
theorem long_pruned {h : Interaction e} (hh : Sheet d₀ r J z h)
    {a c : Fin h.count → Bool} {I : Finset (Fin h.count)}
    (hi : ∀ i, a i ≠ c i → i ∈ I) (hs : ∀ i ∈ I, (h.supp i).Nonempty)
    {π : Alg e →L[ℂ] Op ι} (hπ : Visible π) {D : Op ι} (hd : IsUnit D)
    {B k g M N P q t : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ k) (hg : 0 ≤ g)
    (hp : ∀ i ∈ I, Observes (h.supp i) (observe π D) B k)
    {b j : Fin h.count → ℕ} {n : ℕ} (hn : PerBin b I n)
    (hf : ∀ i ∈ I, ∀ X, Supported e (ballOn (h.supp i) (j i)) X → Commute (π X) D)
    (hj : ∀ i ∈ I, 2*(b i : ℝ) ≤ g*j i)
    (hM : realSpeed d₀ r J z (g+k+1) ≤ M)
    (hN : 2*(P+q*N)+(realSpeed d₀ r J z (g+k+1)+M)+2 ≤ g*N)
    {u : Finset (Torus L)} (hu : ∀ i ∈ I, (b i:ℝ) ≤ M*(1+|t|) →
      ballOn (h.supp i) ⌈N*(1+|t|)⌉₊ ⊆ u)
    (hr : Admissible π D u (Real.exp ((P+q*N)*(1+|t|)))) :
    ‖similarity D (π (echo (energy (prune h a)) (energy (prune h c)) t))‖ ≤
      Real.exp (echoExponent d₀ B k (binCost r J n) P q N * (1+|t|)) := by
  let F := I.filter fun i => M*(1+|t|) < (b i:ℝ)
  let G := I.filter fun i => (b i:ℝ) ≤ M*(1+|t|)
  let m := fun i => if (b i:ℝ) ≤ M*(1+|t|) then a i else c i
  have hF : F ⊆ I := Finset.filter_subset _ _
  have hG : G ⊆ I := Finset.filter_subset _ _
  have hd₁ : ∀ i, a i ≠ m i → i ∈ F := by
    intro i he
    have e : ¬(b i:ℝ) ≤ M*(1+|t|) := fun p => he (if_pos p).symm
    exact Finset.mem_filter.mpr ⟨hi i (by simpa only [m,if_neg e] using he),lt_of_not_ge e⟩
  have hd₂ : ∀ i, m i ≠ c i → i ∈ G := by
    intro i he
    have e : (b i:ℝ) ≤ M*(1+|t|) := le_of_not_gt fun p => he (if_neg (not_le.mpr p))
    exact Finset.mem_filter.mpr ⟨hi i (by simpa only [m,if_pos e] using he),e⟩
  have hC := binCost_nn r J n
  have h₁ := distant_bins (s := fun i : F => h.supp i)
    (fun i => hs i (hF i.property)) (fun i => cut_support h a m i) (prune_sheet hh a)
    hπ hd (energy_hermitian _) (prune_diff h hd₁) hb hk hg
    (fun i => hp i (hF i.property)) (j := fun i => j i)
    (fun i => hf i (hF i.property)) hC (prune_bin hh hn hF a m)
    (fun i => hj i (hF i.property)) hM (t := t)
    (fun i => (Finset.mem_filter.mp i.property).2.le)
  have h₂ := close_bins (s := fun i : G => h.supp i)
    (fun i => hs i (hG i.property)) (fun i => cut_support h m c i) (fun i => cut_herm h m c i)
    (prune_sheet hh m) hπ hd (prune_diff h hd₂) hb hk hg (fun i => hp i (hG i.property))
    (N := N) (t := t) (M := M) (P := P) (q := q)
    (fun i => hu i (hG i.property) (Finset.mem_filter.mp i.property).2)
    hr hC (prune_bin hh hn hG m c) (fun i => (Finset.mem_filter.mp i.property).2) hN
  rw [← echo_trans _ (energy (prune h m)) _,hπ.2.1,similarity_mul hd,echoExponent,
    add_mul,Real.exp_add]
  apply (norm_mul_le _ _).trans
  exact mul_le_mul (h₁.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) (budget_nn _ (by positivity) hC))))
    h₂ (norm_nonneg _) (Real.exp_pos _).le


end TwoD.B
