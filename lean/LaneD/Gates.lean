import LaneD.GateCount
noncomputable section
open Matrix MeasureTheory Filter Topology Set
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.D
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
set_option linter.unusedSectionVars false
set_option maxHeartbeats 170000

open TwoD.B TwoD.X
open TwoD.J (Mesh vertex volume)
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {F : Interaction e}
variable {d₀ z : ℕ} {r J β C q y : ℝ}

variable (g : Mesh L n h) (D : Interaction e) (b : X.Base g e)

theorem junction_unit (i : Torus n) : junctionU g D b i ∈ unitary (Alg e) :=
  Submonoid.mul_mem _ (bar_unitary g D i) (spin_unitary (b.herm i) (angular_herm g D b i))

theorem junction_local (i : Torus n) : Supported e (blockAt g i) (junctionU g D b i) :=
  sup_mul (bar_local g D i) (supported_mono Finset.subset_union_left (angular_local g D b i).1)

def gate (i : Torus n) : Panel e where
  patch := vertex g i
  region := blockAt g i
  inside := Finset.subset_union_left
  L := junctionU g D b i * boltz (1/2) (b.K i)
  R := entire g D b i
  left := (show IsUnit (junctionU g D b i) from ⟨⟨_,_,(junction_unit g D b i).2,
    (junction_unit g D b i).1⟩,rfl⟩).mul (boltz_pd (b.herm i) _).isUnit
  right := entire_unit g D b i
  ls := sup_mul (junction_local g D b i)
    (supported_mono Finset.subset_union_left (half_local (b.supp i)))
  rs := sup_mul (supported_mono Finset.subset_union_left (angular_local g D b i).2)
    (per_local g D i 1)

def gateParts (i : Torus n) : PanelParts (gate g D b i) where
  U := junctionU g D b i
  G := boltz (1/2) (b.K i)
  unit := junction_unit g D b i
  supp := junction_local g D b i
  core := half_local (b.supp i)
  factor := rfl

theorem gate_weights (F : Interaction e) (β : ℝ) :
    weights (gateParts g (scaled F β) b) Finset.univ.toList =
      frameProd (X.frame (raw g b F β)) := by
  have he : (fun i => panelWeight (gateParts g (scaled F β) b i)) =
      (X.frame (raw g b F β)).patch := by
    funext i
    rw [patch_factor]
    change (_ * entire g (scaled F β) b i) * (_ * entire g (scaled F β) b i)ᴴ = _
    rw [conjTranspose_mul]
    simp only [mul_assoc]
    rfl
  rw [weights,he]
  rfl

end TwoD.D
