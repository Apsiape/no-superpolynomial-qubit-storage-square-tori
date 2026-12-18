import LaneB.JointWindows
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
variable {L h r k : ℕ} {e : Sites (Torus L)} {Z : Finset (Torus L)}
  {v : TwoD.J.Visible} {a : Axes (Torus L)} {m : BandModel e Z v}
  {H : ℝ} {o : Torus L}

def bandSpeed (H q : ℝ) := speed (boxBounds 2 ⌈H⌉₊ H H ⌈H⌉₊ 1) q H

structure SpeedInput (e : Sites (Torus L)) (H : ℝ) (w : Torus L → ℝ) (u : ℝ) where
  W : Torus L → ℝ
  q : ℝ
  majorize : ∀ x, w x ≤ W x
  near : ∀ x y : Torus L, (torusDist y x : ℝ) ≤ H → W x ≤ Real.exp (q*H) * W y
  speed : bandSpeed H q ≤ u
  padding : bandSpeed H q * padCost e w W ≤ u

theorem sheet_driver {F : Interaction e} (hh : Sheet ⌈H⌉₊ H H ⌈H⌉₊ F)
    {w : Torus L → ℝ} {u : ℝ} (hw : ∀ x, 0 ≤ w x) (hs : SpeedInput e H w u) :
    Driven w (energy F) u := by
  have hv : Velocity F hs.W (bandSpeed H hs.q) :=
    velocity_general (fun x => (hw x).trans (hs.majorize x)) (sheet_bounded one_pos hh)
      (fun i y hy x hx => hs.near x y ((hh.2 i).2 y hy x hx))
  have hp : 0 ≤ bandSpeed H hs.q := by
    unfold bandSpeed speed
    have hh := (boxBounds 2 ⌈H⌉₊ H H ⌈H⌉₊ 1).hJ
    have hj : 0 ≤ (boxBounds 2 ⌈H⌉₊ H H ⌈H⌉₊ 1).J₀ := zero_le_one.trans hh
    positivity
  exact pad_driver hw hs.majorize hp hv hs.speed hs.padding

theorem band_drivers (hf : BandForm a o h r k H m) {F : Interaction e}
    (hh : Sheet ⌈H⌉₊ H H ⌈H⌉₊ F)
    {w : Torus L → ℝ} {u : ℝ} (hw : ∀ x, 0 ≤ w x) (hs : SpeedInput e H w u)
    (ht : FreeAt w (zLog (dressed (energy F) (bandY m)) + energy F)) :
    Driven w (energy m.interaction) u ∧ Driven w (energy F) u ∧
    Driven w (zLog (dressed (energy F) (bandY m))) u := by
  have hu := sheet_driver hh hw hs
  exact ⟨sheet_driver hf.localK hw hs,hu,driver_eq (driven_neg hu) (fun x hx => by
    rw [sub_neg_eq_add]; exact ht x hx)⟩


end TwoD.B
