#!/usr/bin/env bash
# Independent solution export for the D comparator. Run after the standard build.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS=1
tag=${1:-joint-d}
[[ "$tag" =~ ^joint-d(-[a-zA-Z0-9]+)?$ && $# -le 1 ]]
out=".lake/$tag"
if [[ -e "$out" || -e wip/joint-inputs || -e wip/joint-modules.txt ]]; then
  echo "Use an unused joint-d tag and a clean wip directory." >&2
  exit 1
fi
check_sources() {
  sha256sum --quiet -c SHA256SUMS
  sha256sum --quiet -c scripts/frozen.sha256
  sha256sum --quiet -c scripts/statementsd.sha256
  for script in gen_challenge gen_challenge_d targets d_targets; do
    python3 -I -B "scripts/$script.py" --check
  done
}
check_sources
sdk=$(lean -j1 -M6144 --print-prefix)
mkdir "$out"
mkdir "$out/lib"
lake env printenv LEAN_PATH >"$out/paths"
(
  # Ordinary project artifacts must be absent from this search path.
  export LEAN_PATH="$PWD/$out/lib"
  IFS=: read -r -a entries <"$out/paths"
  for p in "${entries[@]}"; do
    case "$p" in
      "$PWD"/.lake/packages/*|"$sdk"/lib/lean) LEAN_PATH="$LEAN_PATH:$p" ;;
      "$PWD"/.lake/build/lib/lean) ;;
      *) echo "Unexpected path $p" >&2; exit 1 ;;
    esac
  done
  python3 -I -B wip/join_inputs.py prepare
  cleanup() {
    python3 -I -B wip/join_inputs.py finish || exit 1
    mv wip/joint-modules.txt "$out/modules.txt"
  }
  trap cleanup EXIT
  mapfile -t mods <wip/joint-modules.txt
  i=0
  for mod in "${mods[@]}"; do
    root=.
    case "$mod" in
      JointInputs|Statements|StatementsD|LaneJ.Inputs) root=wip/joint-inputs ;;
    esac
    f=${mod//.//}
    mkdir -p "$out/lib/$(dirname "$f")"
    echo "$(date -Is) $((++i))/${#mods[@]} $mod $root/$f.lean"
    lean -j1 -M6144 --root="$root" -o "$out/lib/$f.olean" "$root/$f.lean"
  done
  test "$i" = 667
  sha256sum --quiet -c SHA256SUMS
  lean -j1 -M6144 wip/AuditJoint.lean >"$out/axioms.log" 2>&1 || {
    tail -20 "$out/axioms.log"; exit 1
  }
  tail -1 "$out/axioms.log"
  grep -Eq '^PASS 667 modules, [0-9]+ compiled declarations$' "$out/axioms.log"
  targets=(Quot Quot.mk Quot.lift Quot.ind TwoD.TheoremD TwoD.NonvacuityD TwoD.Corollary35
    propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq
    Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List
    eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam)
  "$sdk/bin/leanexport" SolutionD -- "${targets[@]}" >"$out/SolutionD.ndjson"
  test -s "$out/SolutionD.ndjson"
  sha256sum "$out/SolutionD.ndjson" | tee "$out/export.sha256"
  stat -c '%s bytes' "$out/SolutionD.ndjson"
)
# Back on the ordinary Lake path, let Lake build and export the reference.
check_sources
sha256sum -c "$out/export.sha256"
result=0
lake comparator --config comparatorD.json --solution-from-export "$out/SolutionD.ndjson" || result=$?
sha256sum -c "$out/export.sha256"
sha256sum --quiet -c SHA256SUMS
exit "$result"
