import LaneB.FinishFlags

/- Adapted from the accepted lane A, J4, LaneJ/Records.lean. -/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

set_option linter.unusedSectionVars false

variable {A : Type} [Ring A] [Algebra ℝ A]

/- Row and column zero lose the head. A positive index decrements.
   At the end every remaining index denotes survival. -/
structure Tile (A : Type) where
  ext : A
  left : ℝ → A
  right : ℝ → A
  protect : A
  reverse : A

def flipTile (p : Tile A) : Tile A :=
  ⟨p.ext,p.right,p.left,p.reverse,p.protect⟩

def joint : List (Tile A) → ℝ → ℝ → ℕ → ℕ → A
  | [], _, _, _, _ => 1
  | t :: ts, a, b, 0, 0 => t.ext * joint ts a b ts.length ts.length
  | t :: ts, a, b, 0, j+1 => t.right b * joint ts a b ts.length j
  | t :: ts, a, b, i+1, 0 => t.left a * joint ts a b i ts.length
  | t :: ts, a, b, i+1, j+1 =>
     (1/2:ℝ) • (t.protect * joint ts (2*a) 0 i j +
        t.reverse * joint ts 0 (2*b) i j)

theorem joint_flip (ts : List (Tile A)) (a b : ℝ) (i j : ℕ) :
    joint (ts.map flipTile) b a j i = joint ts a b i j := by
  induction ts generalizing a b i j with
  | nil => rfl
  | cons t ts ih =>
    cases i <;> cases j <;>
      simp only [List.map_cons, joint, List.length_map, ih, flipTile]
    rw [add_comm]

structure Face (A : Type) where
  d : A
  u : A
  e : A

def projected (p : Face A) : Tile A :=
  ⟨p.d,fun a => p.u + (1/2-a) • p.e,fun _ => p.d,p.u,p.u+p.e⟩

def marginal : List (Face A) → ℝ → ℕ → A
  | [], _, _ => 1
  | t :: ts, c, 0 => t.d * marginal ts c ts.length
  | t :: ts, c, i+1 => (t.u + c • t.e) * marginal ts c i

theorem no_column_loss (ps : List (Face A)) (a b : ℝ) (i : ℕ) :
    joint (ps.map projected) a b i ps.length = marginal ps (1/2) i := by
  induction ps generalizing a b i with
  | nil => rfl
  | cons p ps ih =>
    cases i <;> simp only [List.map_cons, List.length_cons, joint, List.length_map, marginal,
      ih, projected]
    rw [add_mul, add_mul, smul_mul_assoc]
    module

theorem row_sum (ps : List (Face A)) (a b : ℝ) (i : ℕ) :
    ∑ j ∈ Finset.range (ps.length+1), joint (ps.map projected) a b i j =
    ((ps.length:ℝ)+1) • marginal ps (1/2) i +
      (2*a) • (marginal ps 0 i - marginal ps (1/2) i) := by
  induction ps generalizing a b i with
  | nil => simp [joint,marginal]
  | cons p ps ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    cases i
    · simp only [List.map_cons, joint, List.length_map, no_column_loss, projected,
        ← Finset.mul_sum, ih, marginal, Nat.cast_succ]
      simp only [mul_add, mul_smul_comm, mul_sub]
      module
    · simp only [List.map_cons, joint, List.length_map, no_column_loss, projected,
        ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ih, marginal, Nat.cast_succ]
      simp only [mul_add, mul_smul_comm, mul_sub, add_mul, smul_mul_assoc]
      module

def avg (n : ℕ) (f : ℕ → A) := ((n:ℝ)+1)⁻¹ • ∑ j ∈ Finset.range (n+1), f j

theorem cancel_row (ps : List (Face A)) (b : ℝ) (i : ℕ) :
    avg ps.length (joint (ps.map projected) (((ps.length:ℝ)+1)/2) b i) =
      marginal ps 0 i := by
  rw [avg, row_sum, show 2 * (((ps.length:ℝ)+1)/2) = ps.length+1 by ring,
    ← smul_add, add_sub_cancel, inv_smul_smul₀ (by positivity)]

theorem cancel_column (ps : List (Face A)) (a : ℝ) (j : ℕ) :
    avg ps.length (fun i => joint ((ps.map projected).map flipTile) a
      (((ps.length:ℝ)+1)/2) i j) = marginal ps 0 j := by
  simp_rw [joint_flip]
  exact cancel_row ps a j

end TwoD.B
