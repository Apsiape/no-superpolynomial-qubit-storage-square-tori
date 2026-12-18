"""Generate a standalone challenge and solution interface from the single source."""
import json
from pathlib import Path
import re
import sys

text = Path("Statements.lean").read_text(encoding="utf-8")
imports = re.findall(r"^import (.+)$", text, re.M)
assert imports and all(m.startswith("Mathlib.") or m == "Mathlib" for m in imports)
assert not re.search(r"\b(axiom|sorry|admit|unsafe|native_decide|ofReduceBool)\b", text)
names = ["TheoremA", "TheoremB", "Proposition34", "Nonvacuity", "Nontriviality"]
for n in names:
    assert text.count("def " + n + "_statement : Prop") == 1
def targets(proofs, selected=names):
    return "\nnamespace TwoD\n" + "".join(
        f"theorem {n} : {n}_statement := {proofs.get(n, 'by sorry')}\n" for n in selected
    ) + "end TwoD\n"
config = {"challenge_module":"Challenge","solution_module":"Solution",
          "theorem_names":["TwoD." + n for n in names],
          "permitted_axioms":["propext","Quot.sound","Classical.choice"],
          "external_kernels":{"nanoda":["nanoda_bin"]}}
solution = "import Foundation\nimport Integration\n"
proved = {"TheoremA": "TwoD.I.theoremA", "TheoremB": "TwoD.I.theoremB", "Proposition34": "TwoD.I.proposition34"}
files = {"Challenge.lean": text + targets({}), "Solution.lean": solution + targets(proved, names[:3]),
         "comparator.json": json.dumps(config,indent=2) + "\n"}
for path, body in files.items():
    if "--check" in sys.argv:
        assert Path(path).read_bytes() == body.encode(), path
    else:
        Path(path).write_bytes(body.encode())
