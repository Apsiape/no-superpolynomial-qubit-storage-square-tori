"""Prepare a fresh Lean build with the generator's one-module statement boundary.

No input file, declaration, proof body, export or checker is rewritten. The temporary
sources under wip/ combine the original statement bodies, forward two import names,
and append one namespace export to a verbatim copy of LaneJ.Inputs.
"""
from pathlib import Path
from hashlib import sha256
import re
import sys

root = Path(__file__).resolve().parent.parent
assert Path.cwd().resolve() == root
staging = root / "wip" / "joint-inputs"
sources = {}
for name in ("Statements", "StatementsD"):
    data = Path(name + ".lean").read_bytes()
    imports, body = data.split(b"\n\n", 1)
    sources[name] = (imports.splitlines(), body)
    print("Immutable input", name, sha256(data).hexdigest())
header = list(dict.fromkeys(line for imports, _ in sources.values() for line in imports
                            if line != b"import Statements"))
assert all(re.fullmatch(rb"import Mathlib\.[\w.]+", line) for line in header)
joint = b"\n".join(header) + b"\n\n" + b"\n".join(body for _, body in sources.values())
# This is an equality check only. There are no challenge imports or challenge proof terms.
assert Path("ChallengeD.lean").read_bytes().split(b"\nnamespace TwoD\ntheorem TheoremD :", 1)[0] == joint
assert not re.search(rb"\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|ofReduceBool)\b", joint)
assert not (root / "JointInputs.lean").exists()
generated = {"JointInputs.lean": joint, "Statements.lean": b"import JointInputs\n",
             "StatementsD.lean": b"import JointInputs\n"}
# Combining the inputs makes TwoD.rotation visible earlier than usual.
# Preserve the unqualified lookup that LaneX uses for the unitary predicate.
# Namespace export registers a name alias, not a definition or an axiom.
name = "LaneJ/Inputs.lean"
original = Path(name).read_bytes()
assert b"def rotation (U : Op" in original
suffix = b"\nnamespace TwoD.X\nexport TwoD.J (rotation)\nend TwoD.X\n"
generated[name] = original + suffix
assert generated[name].removesuffix(suffix) == original
print("Verbatim", name, sha256(original).hexdigest(), "with only this footer:", suffix.decode())
print("Staged digest", sha256(generated[name]).hexdigest())
allowed = set(Path("scripts/modulesD.txt").read_text().splitlines())
seen, order = set(), []
def walk(mod):
    if mod in seen or mod.startswith("Mathlib."):
        return
    assert mod in allowed and mod not in ("LaneJ.Targets", "Solution", "Integration")
    path = Path(mod.replace(".", "/") + ".lean")
    assert path.is_file() and not path.is_symlink()
    seen.add(mod)
    for dep in re.findall(r"^(?:(?:public|private|meta|all) )*import +([\w.]+)", path.read_text(), re.M):
        walk(dep)
    order.append(mod)

walk("SolutionD")
assert {"Statements", "StatementsD"} <= seen
assert len(order) == 666
assert all(m in seen for m in allowed if m == "LaneD" or m.startswith("LaneD."))
print(len(order), "original modules, including both statement inputs")
print("Joint statement bytes agree with the complete challenge preamble", sha256(joint).hexdigest())
print("The two original import names each forward to JointInputs in this separate build.")
print("The remaining 663 modules compile directly from the main source paths.")

mode, = sys.argv[1:]
if mode == "prepare":
    staging.mkdir()
    (staging / "LaneJ").mkdir()
    for name, data in generated.items():
        (staging / name).write_bytes(data)
    Path("wip/joint-modules.txt").write_text("JointInputs\n" + "\n".join(order) + "\n")
elif mode == "finish":
    assert staging.is_dir() and not staging.is_symlink()
    for name, data in generated.items():
        path = staging / name
        assert not path.is_symlink() and path.read_bytes() == data
    for name in generated:
        (staging / name).unlink()
    (staging / "LaneJ").rmdir()
    staging.rmdir()
else:
    assert mode == "inspect"
