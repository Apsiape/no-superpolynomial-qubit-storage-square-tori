# Lean proofs for the square-torus storage bounds

## Build and audit both solutions

Work in the extracted `lean/` directory. Use the official `leanprover/lean4:v4.35.0` toolchain (for example through elan), Git and network access for the pinned dependencies and Mathlib cache. Keep `lake-manifest.json` in place. Run these commands in order, stopping on any error.

```bash
lake exe cache get
lake build Solution SolutionD
lake env lean -j1 -M6144 scripts/AuditD.lean
```

The only default target, `Solution`, omits Theorem D, `NonvacuityD` and Corollary 3.5. Naming both targets builds all eight proofs. The top-level `Audit.lean` covers only the original 5,116 names. The command above prints the axiom dependencies of 6,154 named declarations across 698 modules, including both solutions. Each list should be empty or a subset of `propext`, `Classical.choice` and `Quot.sound`. For compiler-generated declarations as well, run `lake env lean -j1 -M6144 scripts/AuditDCompiled.lean`.

For a byte check, run `sha256sum -c SHA256SUMS`. To require a complete cache before proceeding to the project build, run `lake build --no-build Mathlib` immediately after the cache download. The [clean-copy receipt](CLEAN-COPY.md) reports the checks on a fresh extraction.

## Formal scope

| Result | Checked declaration | Scope |
|---|---|---|
| Theorem A | `TwoD.TheoremA` | Thermal writes, the contact floor and arbitrary readers. For fixed local bounds and positive inverse temperature, one time exponent works for every floor and positive excess. |
| Theorem B | `TwoD.TheoremB` | Weighted commutator estimate for Hermitian contractions on every positive side length, with one gradient exponent for all requested powers of the error. |
| Theorem D | `TwoD.TheoremD` | Arbitrary qubit encoders and readers under the rotation-averaged floor. For every supplied propagator satisfying `Evolves`, composition, complete positivity and trace preservation are derived. |
| Proposition 3.4 | `TwoD.Proposition34` | Rate and subsequence lower bound for a fixed distinct pair on nonempty finite site sets. |
| Corollary 3.5 | `TwoD.Corollary35` | Davies generator with a Gibbs-stationary Markov addition. The form estimate holds almost everywhere. The evolution conclusion applies to any supplied solution and asserts no existence of dynamics. |
| Thermal example | `TwoD.Nonvacuity` | Zero Hamiltonian, a thermal write and initial Bell score one. |
| Reference form | `TwoD.Nontriviality` | Exact zero-energy linewidth form for orthonormal site lists. |
| Averaged example | `TwoD.NonvacuityD` | Zero Hamiltonian, point mass at the identity rotation and initial Bell score one. |

The definitions are in [Statements.lean](Statements.lean) and [StatementsD.lean](StatementsD.lean). Theorem C has only a proposition definition, `TwoD.TheoremC_statement`, with no proof. Theorems E and F and Corollary 14.1 are outside the formalization. The independent references `Challenge.lean` and `ChallengeD.lean` contain five and three intentional placeholders respectively. Neither is imported by the solutions.

## Optional comparisons on Linux

Complete the standard route first. Use Linux with namespace support and install Bubblewrap separately (tested with 0.9.0). Put `bwrap` on `PATH` or set `COMPARATOR_BWRAP` to its absolute path. Lake runs its own sandbox. Use Bash, GNU coreutils and Python 3.9 or later for the joint script. Set the toolchain binaries first on the search path so that the configurations can find `nanoda_bin`.

```bash
export LEAN_NUM_THREADS=1
export PATH="$(lean -j1 -M6144 --print-prefix)/bin:$PATH"
```

The official Linux x86-64 v4.35.0 distribution includes Lake's comparator, the matching `leanexport` exporter, `leanchecker` for Lean replay and the external kernel `nanoda_bin`. The [release build](https://github.com/leanprover/lean4/blob/v4.35.0/src/CMakeLists.txt#L948-L1054) pins [Nanoda 0.4.19 source](https://github.com/ammkrn/nanoda_lib/tree/3a2407216ee84a75f9e1aead6803d0578be06ae7). These are the SHA-256 digests of the binaries used here.

| Program | SHA-256 |
|---|---|
| `nanoda_bin` | `cbf13950fc4a48f635a0beceeb5ed32dd82568b870cfd081b6391c1f2cf02ba5` |
| `leanexport` | `f6a6483d518a11b323c28b9bac176d2220df0e9fc3230833815db9586669c074` |
| `leanchecker` | `12c38901cdbfab178f1bf6145dd30012e9a3b2c11ca695292a5884fa3cbaddb6` |

### Five original targets

```bash
lake comparator --config comparator.json
```

The [original comparison](evidence/comparator.log) records acceptance by both Nanoda and Lean. Look for both kernel acceptance lines and `Your solution is okay!`.

### Three D targets

```bash
bash scripts/joint_d.sh joint-d
```

Use an unused output tag such as `joint-d-2` for a repeat. The script builds independently under `.lake/<tag>/`, excluding ordinary project binaries. It checks the frozen files and generated inputs, compiles 667 modules, audits their compiled declarations and exports `SolutionD` with the three targets, allowed axioms and Lake primitives. For the tag above its comparator command is

```bash
lake comparator --config comparatorD.json --solution-from-export .lake/joint-d/SolutionD.ndjson
```

The script runs this command itself, checks the raw export hash before and after it, and leaves the export and audit in the tagged directory. The [accepted joint run](wip/joint-comparatorD.log) used the tag `joint-d-2`. Its export SHA-256 was `a1cf7e9eabc2c97edc645e395d1235e41b5cfca29eb58fc9eba935adb67619a0`.

The default modular command `lake comparator --config comparatorD.json` still [fails at `TwoD.rotation`](evidence/comparatorD.log) before kernel replay. Lean 4.35 generates and shares auxiliary proofs within a module. Across a module boundary the same proofs can receive different names. Lake compares those constant names exactly. The same effect occurs inside `TheoremD_statement`. The comparison build makes two adjustments.

1. [The preparation script](wip/join_inputs.py) compiles the two frozen statement bodies together, as the D challenge generator does. It checks the merged imports and bodies against the entire challenge preamble. Two forwarding modules preserve the original import names.
2. With D names visible earlier, `LaneX/Zones.lean` would resolve `rotation` to the map `TwoD.rotation`. A temporary copy of `LaneJ/Inputs.lean` gets the following footer so that `TwoD.X` still sees the predicate `TwoD.J.rotation`.

```lean
namespace TwoD.X
export TwoD.J (rotation)
end TwoD.X
```

No statement, proof, challenge, comparator configuration or raw export was edited. Lake builds and exports the reference itself. The original accepted runs used machine-specific wrappers to protect shared dependencies and expose the toolchain. The portable script repeats the comparison steps without those wrappers, their mounts or their internal file lists.
