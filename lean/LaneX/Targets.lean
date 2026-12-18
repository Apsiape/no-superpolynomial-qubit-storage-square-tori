import LaneX.Presentation

namespace TwoD.X

theorem uniformCuts_of_parts (islands : IslandsPart) (correction : CorrectionPart) :
    TwoD.B.UniformCuts :=
  assemble construction islands correction

theorem uniformCuts_of (islands : TwoD.B.IslandRecovery_statement)
    (correction : TwoD.B.CorrectionRecovery_statement) : TwoD.B.UniformCuts :=
  uniformCuts_of_parts (island_part islands) (correction_part correction)

end TwoD.X

example : TwoD.B.IslandRecovery_statement → TwoD.B.CorrectionRecovery_statement →
    TwoD.B.UniformCuts := TwoD.X.uniformCuts_of
