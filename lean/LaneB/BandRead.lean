import LaneB.FourBalls
import LaneB.Auxiliary
import LaneJ.Inputs
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

variable {Z : Finset (Torus L)} {v : TwoD.J.Visible}

def bandRead (m : BandModel e Z v) : Alg e →L[ℂ] Op (Fin v.z) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun X => X.submatrix (extendCfg Z ∘ m.coord) (extendCfg Z ∘ m.coord)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

theorem read_embed (m : BandModel e Z v) (A : Op (Piece e Z)) :
    bandRead m (embed e Z A) = A.submatrix m.coord m.coord := by
  ext i j
  exact embed_entry Z A (m.coord i) (m.coord j)

theorem read_sheet (m : BandModel e Z v) (X : Op (Fin v.z)) :
    bandRead m (TwoD.J.onSheet m X) = X := by
  rw [TwoD.J.onSheet,read_embed]
  ext i j
  simp

theorem sheet_read (m : BandModel e Z v) {X : Alg e} (h : Supported e Z X) :
    TwoD.J.onSheet m (bandRead m X) = X := by
  obtain ⟨A,rfl⟩ := h
  rw [read_embed,TwoD.J.onSheet]
  congr 1
  ext i j
  simp

theorem read_one (m : BandModel e Z v) : bandRead m 1 = 1 := by
  rw [← embed_identity e Z,read_embed]
  ext i j
  simp [Matrix.one_apply]

theorem read_mul (m : BandModel e Z v) {X Y : Alg e} (hx : Supported e Z X)
    (hy : Supported e Z Y) : bandRead m (X*Y) = bandRead m X * bandRead m Y := by
  obtain ⟨A,rfl⟩ := hx
  obtain ⟨B,rfl⟩ := hy
  rw [← embed_mul,read_embed,read_embed,read_embed,Matrix.submatrix_mul_equiv]

theorem read_adj (m : BandModel e Z v) (X : Alg e) : bandRead m Xᴴ = (bandRead m X)ᴴ := rfl

theorem read_unit (m : BandModel e Z v) {X : Alg e} (hx : Supported e Z X)
    (hu : X ∈ unitary (Alg e)) : TwoD.J.rotation (bandRead m X) := by
  constructor
  · rw [← read_adj,← read_mul m hx (supported_adjoint hx),show X*Xᴴ = 1 from hu.2,read_one]
  · rw [← read_adj,← read_mul m (supported_adjoint hx) hx,show Xᴴ*X = 1 from hu.1,read_one]

def bandLift (m : BandModel e Z v) : Alg e →L[ℂ] VisibleOp v :=
  (liftC (Fin v.y)).comp ((external (Fin v.j)).comp (bandRead m))

theorem bandLift_mul (m : BandModel e Z v) {X Y : Alg e} (hx : Supported e Z X)
    (hy : Supported e Z Y) : bandLift m (X*Y) = bandLift m X * bandLift m Y := by
  change liftR (Fin v.y) (external (Fin v.j) (bandRead m (X*Y))) = _
  rw [read_mul m hx hy,external_mul,lift_mul]
  rfl

theorem bandLift_one (m : BandModel e Z v) : bandLift m 1 = 1 := by
  change liftR (Fin v.y) (external (Fin v.j) (bandRead m 1)) = 1
  rw [read_one,external_one,lift_one]

theorem bandLift_unit (m : BandModel e Z v) {X : Alg e} (hx : Supported e Z X)
    (hu : X ∈ unitary (Alg e)) : bandLift m X ∈ unitary (VisibleOp v) := by
  have he : bandLift m Xᴴ = (bandLift m X)ᴴ := by
    change liftR (Fin v.y) (external (Fin v.j) (bandRead m Xᴴ)) = _
    rw [read_adj,external_adj,lift_adj]
    rfl
  constructor
  · change (bandLift m X)ᴴ * bandLift m X = 1
    rw [← he,← bandLift_mul m (supported_adjoint hx) hx,show Xᴴ*X = 1 from hu.1,bandLift_one]
  · change bandLift m X * (bandLift m X)ᴴ = 1
    rw [← he,← bandLift_mul m hx (supported_adjoint hx),show X*Xᴴ = 1 from hu.2,bandLift_one]


end TwoD.B
