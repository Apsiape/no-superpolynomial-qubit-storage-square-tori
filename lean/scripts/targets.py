"""Walk Integration, then check the public Solution wrappers and audit both."""
import collections
import json
from pathlib import Path
import re
import sys

def emit(p, body):
    if "--check" in sys.argv:
        assert Path(p).read_bytes() == body.encode(), p
    else:
        Path(p).write_bytes(body.encode())

modules = {}
def visit(m):
    if m in modules or m.startswith("Mathlib."):
        return
    p = Path(m.replace(".", "/") + ".lean")
    s = p.read_text()
    modules[m] = (p, s)
    for dep in re.findall(r"^(?:(?:public|private|meta|all)\s+)*import\s+([\w.]+)", s, re.M):
        visit(dep)

visit("Integration")
roots = ["LaneA", "LaneB", "LaneJ", "LaneX", "Foundation", "Integration"]
expected = {Path(m+".lean") for m in roots + ["Statements", "Interfaces"]}
for m in roots:
    expected.update(Path(m).rglob("*.lean"))
actual = {p for p,s in modules.values()}
assert expected == actual, expected ^ actual
visit("Solution")
assert len(modules) == len(expected)+1

counts = collections.Counter()
names = []
proofs = 0
for m,(p,s) in sorted(modules.items()):
    root = m.split(".")[0]
    ns = "TwoD."+root[-1] if root.startswith("Lane") else "TwoD.I" if root == "Integration" else "TwoD"
    assert re.findall(r"^namespace ([\w.]+)$",s,re.M) == [ns], p
    assert s.count("namespace ") == 1, p
    assert not re.search(r"\b(import Challenge|import Solution|axiom|sorry|sorryAx|admit|unsafe|native_decide|ofReduceBool|debug\.skipKernelTC)\b",s), p
    found = re.findall(r"^(theorem|lemma|def|abbrev|structure|inductive) (\S+)",s,re.M)
    assert len(found) == len(re.findall(r"\b(?:theorem|lemma|def|abbrev|structure|inductive)\s+\S+",s)), p
    for kind,n in found:
        names.append(ns+"."+n)
        proofs += int(kind in ("theorem","lemma"))
        counts[ns] += 1
assert len(names) == len(set(names))

public = json.loads(Path("comparator.json").read_bytes())["theorem_names"]
core = public + ["TwoD.I.theoremA","TwoD.I.theoremB","TwoD.I.proposition34"]
assert len(set(core)) == 8 and set(core) <= set(names)
emit("scripts/modules.txt", "".join(m+"\n" for m in sorted(modules)))
emit("scripts/targets.txt", "".join(n+"\n" for n in names))
emit("scripts/core.txt", "".join(n+"\n" for n in core))
emit("Audit.lean", "import Integration\nimport Solution\n\n"+"".join("#print axioms "+n+"\n" for n in names))
print(proofs, "theorems in",len(names),"named source declarations across",len(modules),"modules including Solution")
print(dict(counts))
