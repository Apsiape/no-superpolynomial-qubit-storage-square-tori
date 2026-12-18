import LaneB.FourBalls
import LaneB.VisibleFlow
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {L : ℕ} {e : Sites (Torus L)} {d₀ z : ℕ} {r J : ℝ} {τ : Type} [Fintype τ]

def fourAt (x y z w : Torus L) (n : ℕ) :=
  ballOn {x} n ∪ ballOn {y} n ∪ ballOn {z} n ∪ ballOn {w} n

theorem expands_four {x y z w : Torus L} {n j : ℕ} {s : Finset (Torus L)}
    (hs : s ⊆ fourAt x y z w n) : ballOn s j ⊆ fourAt x y z w (n+j) := by
  intro a ha
  obtain ⟨u,hu,hua⟩ := (Finset.mem_filter.mp ha).2
  have h (b : Torus L) (h' : torusDist b u ≤ n) : torusDist b a ≤ n+j :=
    (torus_triangle b u a).trans (Nat.add_le_add h' hua)
  specialize hs hu
  simp only [fourAt,ballOn,Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_singleton,exists_eq_left] at hs ⊢
  exact hs.imp (Or.imp (Or.imp (h x) (h y)) (h z)) (h w)

def ballCost (B k r : ℝ) := (B * Real.exp (k*⌈r⌉₊))^2

theorem ball_root {h : Interaction e} (hh : Sheet d₀ r J z h)
    {π : Alg e →L[ℂ] Op ι} {D : Op ι} {B k : ℝ} (hπ : Visible π) (hd : IsUnit D)
    (hb : 0 < B) (hB : ∀ x : Torus L, ∀ j : ℕ, Admissible π D (ballOn {x} j) (B * Real.exp (k*j)))
    {i : Fin h.count} (hi : (h.supp i).Nonempty) :
    Observes (h.supp i) (observe π D) (ballCost B k r) (2*k) := by
  obtain ⟨a,ha⟩ := hi
  intro n X hx
  have hs : ballOn (h.supp i) n ⊆ ballOn {a} (⌈r⌉₊+n) := by
    intro y hy
    obtain ⟨x,hx',hxy⟩ := (Finset.mem_filter.mp hy).2
    have he : torusDist a x ≤ ⌈r⌉₊ := Nat.cast_le.mp (((hh.2 i).2 a ha x hx').trans (Nat.le_ceil _))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      a,Finset.mem_singleton_self _,(torus_triangle a x y).trans (Nat.add_le_add he hxy)⟩
  apply (region_operator hπ hd (by positivity : 0 < B*Real.exp (k*↑(⌈r⌉₊+n)))
    (cover_single (hB a _)) (supported_mono hs hx)).trans_eq
  rw [ballCost,Nat.cast_add,mul_add,Real.exp_add,← mul_assoc B,mul_pow _ (Real.exp _),
    ← Real.exp_nat_mul]
  push_cast
  rw [mul_assoc (2:ℝ)]

def baseLog (B k F : ℝ) := 8 * |Real.log B| + 8*k*(F+2)

theorem four_cost {B k F N T : ℝ} (hb : 0 < B) (hk : 0 ≤ k) (hf : 0 ≤ F)
    (hn : 0 ≤ N) (ht : 1 ≤ T) :
    B^8 * Real.exp (8*k*↑(⌈F*T⌉₊+⌈N*T⌉₊)) ≤ Real.exp ((baseLog B k F+8*k*N)*T) := by
  have ht' : 0 ≤ T := zero_le_one.trans ht
  have he : B^8 = Real.exp (8*Real.log B) := by
    rw [show (8:ℝ) = (↑(8:ℕ) : ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hb]
  rw [he,← Real.exp_add,Real.exp_le_exp,Nat.cast_add]
  have hc := add_le_add (Nat.ceil_lt_add_one (mul_nonneg hf ht')).le
    (Nat.ceil_lt_add_one (mul_nonneg hn ht')).le
  have h := (le_abs_self (Real.log B)).trans (le_mul_of_one_le_right (abs_nonneg _) ht)
  unfold baseLog
  nlinarith [mul_le_mul_of_nonneg_left hc hk, mul_le_mul_of_nonneg_left ht hk]


end TwoD.B
