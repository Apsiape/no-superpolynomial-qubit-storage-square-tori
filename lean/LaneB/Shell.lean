import LaneB.Locality
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

theorem path_sum (q v t : ℝ) (n : ℕ) (ht : 0 ≤ t) (hv : 0 ≤ v) :
    (∑ j ∈ Finset.range n, (v*t)^j / (j.factorial : ℝ) * Real.exp (q*j)) ≤
    Real.exp (v*t*Real.exp q) := by
  refine le_trans (le_of_eq ?_) (Real.sum_le_exp_of_nonneg (by positivity) n)
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm q,Real.exp_nat_mul,mul_pow (v*t)]
  ring

theorem supported_sub {s : Finset S} {X Y : Alg d} (hx : Supported d s X)
    (hy : Supported d s Y) : Supported d s (X-Y) :=
  support_iff_miss.mpr fun x h a b =>
    (support_iff_miss.mp hx x h a b).sub_left (support_iff_miss.mp hy x h a b)

theorem twirl_adj (x : S) (X : Alg d) : (twirl x X)ᴴ = twirl x Xᴴ := by
  rw [twirl_pull,pull_adj,← twirl_pull]

theorem avg_adj (s : Finset S) (X : Alg d) : (averageOut s X)ᴴ = averageOut s Xᴴ := by
  induction s using Finset.induction_on with
  | empty => simp [avg_empty]
  | @insert x s hx ih => rw [avg_insert hx,twirl_adj,ih,avg_insert hx]

theorem avg_neg (s : Finset S) (X : Alg d) : averageOut s (-X) = -averageOut s X := by
  have h0 : averageOut s 0 = (0:Alg d) := norm_le_zero_iff.mp (by simpa using avg_norm s (0:Alg d))
  simpa [h0] using avg_sub s 0 X

variable {L : ℕ} {e : Sites (Torus L)}

theorem ball_mono (s : Finset (Torus L)) {i j : ℕ} (h : i ≤ j) :
    ballOn s i ⊆ ballOn s j := by
  intro x hx
  obtain ⟨hu,y,hy,hd⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨hu,y,hy,hd.trans h⟩

theorem torus_le (x y : Torus L) : torusDist x y ≤ L := by
  simp only [torusDist,cycleDist]; omega

theorem trunc_terminal {s : Finset (Torus L)} (hs : s.Nonempty) (X : Alg e) :
    truncate s L X = X := by
  obtain ⟨x,hx⟩ := hs
  have he : ballOn s L = Finset.univ :=
    Finset.eq_univ_of_forall fun y => Finset.mem_filter.mpr ⟨Finset.mem_univ _,x,hx,torus_le _ _⟩
  rw [truncate,he,Finset.compl_univ,avg_empty]

def shell (s : Finset (Torus L)) (X : Alg e) : ℕ → Alg e
  | 0 => truncate s 0 X
  | n+1 => truncate s (n+1) X - truncate s n X

theorem shell_supported (s : Finset (Torus L)) (X : Alg e) (n : ℕ) :
    Supported e (ballOn s n) (shell s X n) := by
  cases n with
  | zero => exact trunc_supported _ _ _
  | succ n =>
    rw [shell]
    exact supported_sub (trunc_supported _ _ _)
      (supported_mono (ball_mono _ (Nat.le_succ _)) (trunc_supported _ _ _))

theorem shell_sum (s : Finset (Torus L)) (X : Alg e) (m : ℕ) :
    ∑ n ∈ Finset.range (m+1), shell s X n = truncate s m X := by
  induction m with
  | zero => simp [shell]
  | succ m ih => rw [Finset.sum_range_succ,ih,shell,add_sub_cancel]

theorem shell_exact {s : Finset (Torus L)} (hs : s.Nonempty) (X : Alg e) :
    ∑ n ∈ Finset.range (L+1), shell s X n = X :=
  (shell_sum s X L).trans (trunc_terminal hs X)

theorem shell_anti (s : Finset (Torus L)) {X : Alg e} (h : Xᴴ = -X) (n : ℕ) :
    (shell s X n)ᴴ = -shell s X n := by
  cases n <;> simp only [shell,truncate,conjTranspose_sub,avg_adj,h,avg_neg]; abel

theorem shell_bound (s : Finset (Torus L)) (X : Alg e) {C q : ℝ} (hq : 0 ≤ q)
    (h : ∀ j : ℕ, ‖X-truncate s j X‖ ≤ C * Real.exp (-q*j)) (n : ℕ) :
    ‖shell s X (n+1)‖ ≤ 2*C*Real.exp (-q*n) := by
  have hc : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  rw [shell]
  apply (norm_sub_le_norm_sub_add_norm_sub _ X _).trans
  rw [norm_sub_rev _ X]
  apply (add_le_add (h (n+1)) (h n)).trans
  rw [mul_assoc,two_mul]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ hc
  rw [Real.exp_le_exp, Nat.cast_succ]
  linarith

end TwoD.B
