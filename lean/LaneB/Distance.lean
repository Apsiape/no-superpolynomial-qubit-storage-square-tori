import Foundation
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

variable {L : ℕ}

def delta (x y : Fin L) : ℕ := (x.val-y.val) + (y.val-x.val)

theorem delta_triangle (x y z : Fin L) : delta x z ≤ delta x y + delta y z := by
  unfold delta; omega

theorem delta_perimeter (x y z : Fin L) : delta x y + delta y z + delta x z ≤ L+L := by
  unfold delta; omega

theorem delta_symm (x y : Fin L) : delta x y = delta y x := add_comm _ _

theorem cycle_triangle (x y z : Fin L) :
    cycleDist x z ≤ cycleDist x y + cycleDist y z := by
  have h := delta_triangle x y z
  have h1 := delta_triangle x z y
  have h2 := delta_triangle y x z
  rw [delta_symm z y] at h1
  rw [delta_symm y x] at h2
  have h3 := delta_perimeter x y z
  change min (delta x z) (L-delta x z) ≤ min (delta x y) (L-delta x y) + min (delta y z) (L-delta y z)
  omega

theorem torus_triangle (x y z : Torus L) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  have h := cycle_triangle x.1 y.1 z.1
  have k := cycle_triangle x.2 y.2 z.2
  unfold torusDist
  omega

theorem torus_symm (x y : Torus L) : torusDist x y = torusDist y x := by
  simp only [torusDist,cycleDist,add_comm]

theorem torus_refl (x : Torus L) : torusDist x x = 0 := by simp [torusDist,cycleDist]

def distanceTo (s : Finset (Torus L)) (x : Torus L) : ℕ :=
  if h : s.Nonempty then s.inf' h (fun y => torusDist y x) else L

theorem dist_le {s : Finset (Torus L)} {y : Torus L} (hy : y ∈ s) (x : Torus L) :
    distanceTo s x ≤ torusDist y x := by
  rw [distanceTo, dite_eq_left (show s.Nonempty from ⟨y,hy⟩)]
  exact Finset.inf'_le _ hy

theorem dist_mem {s : Finset (Torus L)} {x : Torus L} (hx : x ∈ s) :
    distanceTo s x = 0 := Nat.eq_zero_of_le_zero ((dist_le hx x).trans_eq (torus_refl x))

theorem dist_lipschitz (s : Finset (Torus L)) (x y : Torus L) :
    distanceTo s x ≤ distanceTo s y + torusDist y x := by
  by_cases h : s.Nonempty
  · obtain ⟨z,hz,e⟩ := Finset.exists_mem_eq_inf' h (fun z => torusDist z y)
    have he : distanceTo s y = torusDist z y := by rw [distanceTo,dite_eq_left h,e]
    rw [he]
    exact (dist_le hz x).trans (torus_triangle z y x)
  · simp [distanceTo,h]

theorem ball_iff {s : Finset (Torus L)} (h : s.Nonempty) (x : Torus L) (j : ℕ) :
    x ∈ ballOn s j ↔ distanceTo s x ≤ j := by
  simp only [ballOn,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨y,hy,g⟩; exact (dist_le hy x).trans g
  · intro g
    obtain ⟨z,hz,e⟩ := Finset.exists_mem_eq_inf' h (fun z => torusDist z x)
    rw [distanceTo,dite_eq_left h,e] at g
    exact ⟨z,hz,g⟩

def spatial (s : Finset (Torus L)) (q : ℝ) (x : Torus L) : ℝ :=
  Real.exp (q * distanceTo s x)

theorem spatial_mul (s : Finset (Torus L)) {q r : ℝ} (hq : 0 ≤ q)
    {x y : Torus L} (h : (torusDist y x : ℝ) ≤ r) :
    spatial s q x ≤ Real.exp (q*r) * spatial s q y := by
  rw [spatial,spatial,← Real.exp_add, Real.exp_le_exp, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hq
  have he : (distanceTo s x : ℝ) ≤ (distanceTo s y : ℝ) + (torusDist y x : ℝ) := by
    exact_mod_cast dist_lipschitz s x y
  exact he.trans (by rw [add_comm]; gcongr)

end TwoD.B
