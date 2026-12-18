"""Reproduce the independent D challenge. Use --checkpoint while proofs are open."""
from pathlib import Path
from argparse import ArgumentParser
import re
import json

parser = ArgumentParser()
parser.add_argument("--check", action="store_true")
parser.add_argument("--checkpoint", action="store_true",
                    help="Keep the unresolved SolutionD wrappers in wip/.")
args = parser.parse_args()

def split(path, allow_base):
    text = Path(path).read_text(encoding="utf-8")
    header, body = text.split("\n\n", 1)
    modules = []
    for line in header.splitlines():
        m = re.fullmatch(r"import ([\w.]+)", line)
        assert m and (m[1].startswith("Mathlib.") or (allow_base and m[1] == "Statements")), line
        modules.append(m[1])
    assert not re.search(r"\b(import|axiom|sorry|sorryAx|admit|unsafe|native_decide|ofReduceBool)\b", body)
    assert ("Statements" in modules) == allow_base
    return modules, body

base, s = split("Statements.lean", False)
extra, d = split("StatementsD.lean", True)
imports = list(dict.fromkeys(m for m in base + extra if m != "Statements"))
assert imports and all(m.startswith("Mathlib.") for m in imports)
targets = {"TheoremD":"theoremD", "NonvacuityD":"nonvacuityD", "Corollary35":"corollary35"}
def wrappers(reference, omit=()):
    out = "\nnamespace TwoD\n"
    for name, proof in targets.items():
        assert d.count("def "+name+"_statement : Prop") == 1
        if name in omit:
            continue
        value = "by sorry" if reference else "TwoD.D."+proof
        out += f"theorem {name} : {name}_statement := {value}\n"
    return out + "end TwoD\n"

cfg = json.loads(Path("comparator.json").read_bytes())
cfg.update(challenge_module="ChallengeD", solution_module="SolutionD",
           theorem_names=["TwoD."+n for n in targets])
challenge = "".join("import "+m+"\n" for m in imports) + "\n" + s + "\n" + d + wrappers(True)
prologue = "import Foundation\nimport StatementsD\nimport LaneD\n"
solution = prologue + wrappers(False)

def emit(name, text):
    p = Path(name)
    if args.check:
        assert p.read_bytes() == text.encode(), name
    else:
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(text.encode())

emit("ChallengeD.lean", challenge)
emit("comparatorD.json", json.dumps(cfg,indent=2)+"\n")
if args.checkpoint:
    emit("wip/SolutionD.lean", solution)
    emit("SolutionD.lean", prologue + wrappers(False, {"TheoremD"}))
else:
    emit("SolutionD.lean", solution)
