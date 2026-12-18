import LaneB.GridLines
noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Kronecker Classical ComplexOrder MatrixOrder
namespace TwoD.B
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {S : Type} [Fintype S] [DecidableEq S] {d : Sites S}

set_option linter.unusedSectionVars false


theorem grid : TwoD.J.Grid := by
  refine ⟨360000,1,?_⟩
  intro h hh L hL
  obtain ⟨n,hn,h200,ha,hb⟩ := grid_count L h hh hL
  obtain ⟨u⟩ := build_lines hh hn ha hb
  exact ⟨n,⟨⟨u,u,hn,h200⟩⟩⟩


end TwoD.B
