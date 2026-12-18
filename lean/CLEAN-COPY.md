# Clean-copy verification

**PASS — 17 December 2026, 08:11:48–09:46:24 PST (UTC−08:00).** Lean and Nanoda accepted five targets by the ordinary comparison and three by the joint D comparison. The standard proof build and both axiom audits used the ordinary, separate statement modules.

## Bytes tested

The input was an archive of this directory without build artifacts. Its 729-entry `SHA256SUMS` had SHA-256

```text
fdd46a5a443771e6da88e86ad0f56cc5b8d3facf669477ec207d4502a6c0eed0
```

Both the initial check at 08:11:48 and the post-build `sha256sum -c SHA256SUMS` at 09:46:22 passed on all 729 entries. The manifest itself also kept the same digest. This includes the original `lake-manifest.json` with SHA-256 `bf2fa5cae893b7ac01ea7890ce9387638495f5cb9e92cb8a038c2e78ec40cf4f`.

This receipt was added after the test. To check the distributed files and recover the digest of the tested manifest, run

```bash
sha256sum --quiet -c SHA256SUMS
grep -v '  CLEAN-COPY\.md$' SHA256SUMS | sha256sum
```

## Environment

The extraction began on Linux x86-64 in WSL with fresh home, cache and temporary directories, no `.lake`, and no local dependency copies. Only the package archive and an external resource monitor were transferred. The monitor used an exclusive lock, required at least 8 GiB available after locking and sampled process memory with a 6,291,456 KiB stop threshold. Peak sampled RSS was 5,429,684 KiB for one process and 6,240,348 KiB summed over active tools. At most one Lean process was observed. The build used `LEAN_NUM_THREADS=1` and the project's `-j1 -M6144` settings.

| Component | Identity |
|---|---|
| Toolchain | `leanprover/lean4:v4.35.0` |
| Lean commit | `eb6cafb7290e8bd5f2937522d8d804f58f02bafc` |
| Lake | `5.0.0-src+eb6cafb` |
| Mathlib | `56a005855ea17e0b0958f73ec801ae140b0a1679` |
| Elan and Git | 4.2.4 and 2.43.0 |
| Export and replay | Bundled `leanexport`, `leanchecker` and Nanoda 0.4.19, with binary hashes in the [README](README.md) |
| Comparator sandbox | Separately provisioned Bubblewrap 0.9.0 |

## Source, build and audit

| Time (PST) | Check | Result |
|---|---|---|
| 08:11:48–49 | Source scans and frozen lists | 704 Lean files outside the two challenges passed the prohibited-word scan. None of the 698 proof modules imported either challenge or either solution. Both frozen lists verified. |
| 08:11:49 | Generation checks | `gen_challenge.py`, `gen_challenge_d.py`, `targets.py` and `d_targets.py` each passed with `--check`. |
| 08:13:16 | `lake exe cache get` | 9,031 files decompressed. All nine Git checkouts matched the manifest revisions. |
| 08:13:21 | `lake build --no-build Mathlib` | All 9,046 jobs current. No Mathlib module was compiled in any step. |
| 08:41:46 | `lake build Solution SolutionD Challenge ChallengeD` | 3,958 jobs completed. All 700 project modules accounted for. The only placeholder warnings came from `Challenge.lean` (five) and `ChallengeD.lean` (three). |
| 08:41:54 | `lake env lean -j1 -M6144 scripts/AuditD.lean` | 6,154 distinct names, one line per entry of `scripts/targetsD.txt`, including all eight public targets. |
| 08:42:00 | `lake env lean -j1 -M6144 scripts/AuditDCompiled.lean` | 11,763 compiled declarations across 698 modules passed. |

The union of axiom dependencies was exactly `propext`, `Classical.choice` and `Quot.sound`. Of the named declarations, 90 used none, 110 used a nonempty proper subset and 5,954 used all three. The audit printed

```text
'TwoD.TheoremD' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Comparator results

Both routes used the pinned toolchain's binaries first on `PATH`, with `COMPARATOR_BWRAP` pointing to the separate executable. The resource monitor added no sandbox or read-only mounts. Lake used its own sandbox throughout. Both initial attempts stopped before replay because the invoking account's group lacked traversal permission on a parent of the toolchain. Running with the toolchain owner's group resolved access. No shared permissions, sources, configurations or exports were changed. The Mathlib preflight passed again at 09:10:23.

| Commands run from the package root | Result |
|---|---|
| `lake comparator --config comparator.json` | 09:10:23–09:13:50. Exit 0. Both kernels accepted Theorems A and B, Proposition 3.4, Nonvacuity and Nontriviality. |
| `bash scripts/joint_d.sh joint-d-group` | 09:13:50–09:46:21. Exit 0. All 667 joint modules and 11,414 compiled declarations passed the joint audit. Both kernels accepted Theorem D, NonvacuityD and Corollary 3.5. |

The second command ran `lake comparator --config comparatorD.json --solution-from-export .lake/joint-d-group/SolutionD.ndjson`. Two independent joint builds produced byte-identical 640,925,556-byte exports matching the expected SHA-256

```text
a1cf7e9eabc2c97edc645e395d1235e41b5cfca29eb58fc9eba935adb67619a0
```

The script verified the raw export before and after comparison. The unflagged modular D comparison is a separate, known failure at `TwoD.rotation`. The [README](README.md) explains the module boundary and the temporary namespace export. The three shipped logs record the earlier comparisons. The times and results above refer to the fresh extraction.
