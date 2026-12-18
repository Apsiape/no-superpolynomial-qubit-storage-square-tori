import LaneB.Support
import LaneJ.Inputs
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {a : Axes S} {h r k : ℕ} {A B q : ℝ}

theorem expanded_sum {v : ℕ → Finset S} (s : ℕ) (Y : ℕ → Alg d)
    (hy : ∀ n, Supported d (v (s+n)) (Y n)) (I : Finset ℕ) :
    Expanded d v q (∑ n ∈ I, Y n) (∑ n ∈ I, Real.exp (q*((s+n:ℕ):ℝ))*‖Y n‖) := by
  induction I using Finset.induction_on with
  | empty =>
    have hz : Supported d (v 0) 0 := by simpa using project_support (d := d) (v 0) 0
    simpa using (Expanded.single (q := q) (s := v) 0 hz)
  | @insert i I hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact Expanded.add (.single _ (hy i)) ih

def radialOffset (a : Axes S) (R : ℕ) := fun x => offset (a.R x) R

def sideOffset (a : Axes S) (D : ℕ) := fun x => offset (a.d x) D

def bothOffsets (a : Axes S) (R D : ℕ) := paired (radialOffset a R) (sideOffset a D)

theorem envelope_zone (a : Axes S) (R D j : ℕ) :
    envelope a R D j = a.active ∩ zone (bothOffsets a R D) j := by
  ext x
  simp only [envelope,Finset.mem_filter,Finset.mem_inter,mem_zone,bothOffsets,
    paired,radialOffset,sideOffset,max_le_iff]

theorem expanded_envelope {R D s : ℕ} {K : ℝ} {X : Alg d}
    (hx : Supported d a.active X) (hu : Expansion (bothOffsets a R D) s q K X) :
    Expanded d (envelope a R D) q X (Real.exp (q*s)*K) := by
  obtain ⟨N,Y,he,hy,hb⟩ := hu
  have hz (n) : Supported d (envelope a R D (s+n)) (projectOnto d a.active (Y n)) := by
    rw [envelope_zone]
    simpa only [project_inter,project_fixed (hy n)] using
      project_support (a.active ∩ zone (bothOffsets a R D) (s+n)) (Y n)
  have ht := expanded_sum (q := q) s _ hz (Finset.range (N+1))
  rw [← map_sum,he,project_fixed hx] at ht
  refine ht.relax (le_trans ?_ (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Nat.cast_add,mul_add,Real.exp_add,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (project_norm _ _) (Real.exp_pos _).le) (Real.exp_pos _).le

theorem support {D : Drive d}
    (hu : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ D.radii t, ∀ z ∈ D.sites t s,
      Supported d a.active (D.letter t s z) ∧ ∃ K,
      Expansion (bothOffsets a (radial h r k z.2 z.1) (transverse k z.2 z.1)) s 14 K
        (D.letter t s z) ∧ Real.exp (14*s)*K ≤ Real.exp (A*((s:ℝ)+1))*D.priceAt t s z) :
    TwoD.J.Support a h r k A D := by
  intro t ht s hs z hz
  obtain ⟨hx,K,hy,hb⟩ := hu t ht s hs z hz
  exact (expanded_envelope hx hy).relax hb


end TwoD.B
