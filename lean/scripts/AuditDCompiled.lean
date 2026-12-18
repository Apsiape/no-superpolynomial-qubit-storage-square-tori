import Solution
import SolutionD
import Lean

open Lean

-- Inspect the constants stored in each project module, including generated ones.
set_option maxHeartbeats 0 in
run_elab do
  let env ← getEnv
  let expected ← IO.FS.lines "scripts/modulesD.txt"
  let mut seen := 0
  let mut total := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    if expected.contains m.toString then
      seen := seen + 1
      for n in md.constNames do
        let axs ← collectAxioms n
        for ax in axs do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "Unexpected dependency {ax} in {n}"
        IO.println s!"{m} {n} {axs}"
        total := total + 1
  unless seen == expected.size && total > 0 do
    throwError "Incomplete module coverage ({seen} of {expected.size})"
  IO.println s!"PASS {seen} modules, {total} compiled declarations"
