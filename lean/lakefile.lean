import Lake
open Lake DSL
package TwoD where
  moreLeanArgs := #["-j1", "-M6144"]
require mathlib from git "https://github.com/leanprover-community/mathlib4" @ "56a005855ea17e0b0958f73ec801ae140b0a1679"
lean_lib Statements
lean_lib Interfaces
lean_lib Foundation
lean_lib LaneA
lean_lib LaneJ
lean_lib LaneB
lean_lib LaneX
lean_lib Integration
lean_lib Challenge
@[default_target] lean_lib Solution

lean_lib StatementsD
lean_lib LaneD
lean_lib ChallengeD
lean_lib SolutionD
