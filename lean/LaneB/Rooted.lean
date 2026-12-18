import LaneB.Families
import LaneB.Projected
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {L : ℕ} {e : Sites (Torus L)} {d₀ z a b m : ℕ} {r J : ℝ}
variable {τ : Type} [Fintype τ]

def coordinate (p : Torus L → ℕ) (a : ℕ) :=
  ∀ x y, p x ≤ p y + a * torusDist y x

theorem window_ball {p : Torus L → ℕ} (hp : coordinate p a)
    {s : Finset (Torus L)} {k : ℕ} (hs : s ⊆ window p k b) (j : ℕ) :
    ballOn s j ⊆ window p k (b+a*j) := by
  intro x hx
  obtain ⟨_,y,hy,he⟩ := Finset.mem_filter.mp hx
  obtain ⟨_,h1,h2⟩ := Finset.mem_filter.mp (hs hy)
  have h3 := hp x y
  have h4 := hp y x
  rw [torus_symm x y] at h4
  have h5 := Nat.mul_le_mul_left a he
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega,by omega⟩

theorem letterCost_nn (y : ℝ) (d₀ : ℕ) (r J : ℝ) (z : ℕ) (q : ℝ) (m : ℕ) :
    0 ≤ letterCost y d₀ r J z q m := by
  have h := kernelCost_nn y 0
  have g := decayCost_nn y d₀ r J z q
  unfold letterCost
  positivity

def rootCost (y : ℝ) (d₀ : ℕ) (r J : ℝ) (z a b m : ℕ) (C R : ℝ) :=
  2 * Real.exp (R*b) * letterCost y d₀ r J z (1+R*a) m * C

theorem rootCost_nn (y : ℝ) (d₀ : ℕ) (r J : ℝ) (z a b m : ℕ) {C : ℝ} (hc : 0 ≤ C) (R : ℝ) :
    0 ≤ rootCost y d₀ r J z a b m C R := by
  unfold rootCost
  have h := letterCost_nn y d₀ r J z (1+R*a) m
  positivity

theorem root_exp {h : Interaction e} (hh : Sheet d₀ r J z h)
    {s : τ → Finset (Torus L)} {V : τ → Alg e}
    (hs : ∀ i, Supported e (s i) (V i)) (hm : ∀ i, (s i).card ≤ m)
    {k : τ → ℕ} {C y R : ℝ} (hb : BinBound k (fun i => ‖V i‖) C)
    (hy : |y| ≤ 1/2) (hr : 0 ≤ R) (a b : ℕ) :
    BinBound (fun ij : τ × Fin (L+1) => k ij.1)
      (fun ij => Real.exp (R*↑(b+a*ij.2.val)) *
        ‖shell (s ij.1) (cutIntegral y (energy h) (V ij.1)) ij.2.val‖)
      (rootCost y d₀ r J z a b m C R) :=
  weighted_bin hb (fun i j => ‖shell (s i) (cutIntegral y (energy h) (V i)) j.val‖)
    (letterCost_nn _ _ _ _ _ _ _) (fun _ => norm_nonneg _)
    (fun i j => cut_shell (by positivity) hy hh (hs i) (hm i) j.val)

theorem cut_projected {h : Interaction e} (hh : Sheet d₀ r J z h)
    {s : τ → Finset (Torus L)} {V : τ → Alg e}
    (hs : ∀ i, Supported e (s i) (V i)) (hm : ∀ i, (s i).card ≤ m)
    (hn : ∀ i, (s i).Nonempty) {k : τ → ℕ} {C y Q : ℝ}
    (hb : BinBound k (fun i => ‖V i‖) C) (hy : |y| ≤ 1/2) (hq : 0 ≤ Q)
    {p : Torus L → ℕ} (hp : coordinate p a) (hw : ∀ i, s i ⊆ window p (k i) b) :
    Projected p (cutIntegral y (energy h) (∑ i, V i))
      (rootCost y d₀ r J z a b m C 0) (rootCost y d₀ r J z a b m C (2*Q+1)) Q := by
  refine ⟨τ × Fin (L+1),inferInstance,fun ij => k ij.1,fun ij => b+a*ij.2.val,
    fun ij => shell (s ij.1) (cutIntegral y (energy h) (V ij.1)) ij.2.val,?_,?_,?_,?_⟩
  · rw [cut_sum (energy_hermitian h) V hy,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    have he := shell_exact (hn i) (cutIntegral y (energy h) (V i))
    rw [Finset.sum_range] at he
    exact he.symm
  · intro ij
    exact supported_mono (window_ball hp (hw ij.1) ij.2.val) (shell_supported _ _ _)
  · simpa only [zero_mul,Real.exp_zero,one_mul] using root_exp hh hs hm hb hy (le_refl 0) a b
  · exact root_exp hh hs hm hb hy (by positivity) a b

end TwoD.B
