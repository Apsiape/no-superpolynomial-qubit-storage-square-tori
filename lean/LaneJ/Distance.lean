import Foundation
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.J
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

end TwoD.J
