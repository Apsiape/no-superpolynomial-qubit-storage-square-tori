import LaneB.Initial
import LaneB.InsideStep
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false

open TwoD.J
attribute [local irreducible] TwoD.J.members
variable {L n h : ℕ} {e : Sites (Torus L)} {g : Mesh L n h} {hn : 100 ∣ n} {f : TwoD.J.Frame e n}

theorem replace {W : Alg e} {C : ℝ} (he : Exterior g W f C) (hn : 100 ∣ n) :
    TwoD.J.Replace g f hn := by
  intro δ hd hd' h
  choose A hA using h
  have hr : Realized g f hn δ A := ⟨⟨_,_,he⟩,hd,hd',hA⟩
  exact ⟨putDisplay g f hn δ A,initial_display hr,fun _ _ ha =>
    ⟨display_positive hr _,replace_outside_step hr ha,inside_step hr ha⟩⟩


end TwoD.B
