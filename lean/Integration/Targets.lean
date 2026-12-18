import LaneA
import LaneJ
import LaneB
import LaneX

namespace TwoD.I

theorem theoremB : TheoremB_statement :=
  TwoD.J.theoremB_of_inputs
    (TwoD.B.inputs_of_cuts
      (TwoD.X.uniformCuts_of TwoD.B.islandRecovery TwoD.B.correctionRecovery))

theorem theoremA : TheoremA_statement :=
  TwoD.A.theoremA_of_theoremB TwoD.I.theoremB

theorem proposition34 : Proposition34_statement :=
  TwoD.A.proposition34

example : TwoD.TheoremA_statement := TwoD.I.theoremA
example : TwoD.TheoremB_statement := TwoD.I.theoremB
example : TwoD.Proposition34_statement := TwoD.I.proposition34

end TwoD.I
