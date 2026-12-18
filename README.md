# No superpolynomial passive qubit storage on square tori

Seth Douglas and Nidhal Mghirbi. Version 3.0.0 (2026-12-17). [All versions on Zenodo (concept DOI 10.5281/zenodo.25304972)](https://doi.org/10.5281/zenodo.25304972).

**This is a preprint. It has not been peer reviewed.**

## Abstract

Can a two-dimensional system store a qubit passively for longer than any power of its size? A cold Ising magnet can protect a classical bit for a time exponential in its side length. On square tori of $N$ sites at fixed positive temperature, we prove a polynomial upper bound on qubit storage time at any fixed Bell fidelity above one half. The Hamiltonian is fixed during storage and may have noncommuting terms. We impose uniform bounds on site dimension, interaction range, term strength and terms per site. The Markovian bath preserves the Gibbs state and satisfies a uniform dissipation bound in every single-site direction. It may be nonlocal and time dependent. After time $N^b$ the Bell fidelity is at most $1/2+o(1)$ as $N$ grows, uniformly over encoders and decoders. Only the temperature and local bounds enter $b$. After a further polynomial time, one measurement followed by state preparation approximates the entire channel in diamond norm, even on entangled inputs. For the canonical linewidth generator with orthonormal site lists and the complete exact Davies–Metropolis bath with Hamiltonian drift, the channel itself becomes entanglement breaking in polynomial time.

## What the paper proves

The setting is a periodic square torus of $N$ sites at fixed positive temperature, with a fixed Hamiltonian whose local terms are uniformly bounded and may fail to commute. The bath is Markovian, preserves the Gibbs state and dissipates in every single-site direction (Section 2 states the assumptions).

- **Theorem A (storage time).** For thermal encodings under quasi-local filtered dynamics, every fixed advantage over one half in Bell fidelity disappears by a polynomial time $N^K$.
- **Theorem B (thermal commutators).** If two Hermitian contractions pass the single-site commutator tests in the Gibbs-weighted norm with errors smaller than every inverse power of $N$, their mutual commutator is just as small.
- **Theorem C (a common measurement basis).** One orthonormal basis works for all Hermitian contractions. Replacing each by a diagonal observable costs at most a polynomial in size times a positive power of its own local commutator error.
- **Theorem D (arbitrary encodings).** After time $N^b$ every encoding and decoding has Bell fidelity at most $1/2+o(1)$. Only the temperature and the local bounds enter $b$.
- **Theorem E.** With the linewidth reference generator, one Gibbs-preserving measure-and-prepare channel at each time $T\ge1$ gives an error bound that is a power law in $T$. The bound depends on size, ancilla dimension and how large the lattice state is relative to the Gibbs state.
- **Theorem F (entanglement breaking).** By time $N^{b+2}$ a measurement followed by state preparation simulates the whole evolution with vanishing diamond-norm error. For the complete exact Davies–Metropolis bath with Hamiltonian drift and for the canonical linewidth generator with orthonormal site lists, the evolution itself breaks all entanglement in polynomial time.

## Lean verification

Theorems A, B and D, Proposition 4.6 and Lemma 2.1 are formalized in Lean 4.35.0 with Mathlib (revision 56a0058), together with two examples and an identity showing that the formal hypotheses are not vacuous. The only axioms are propositional extensionality, classical choice and soundness of quotients. The Lean and Nanoda kernels replay the exported proofs, and a comparator checks the statement files against the build. Theorem C is stated in Lean but not proved there, and Theorems E and F are not formalized. Appendix I of the paper gives the scope.

`lean/README.md` uses the numbering of version 2.2.1: its Proposition 3.4, Corollary 3.5, Corollary 14.1 and Appendix B are Proposition 4.6, Lemma 2.1, Corollary 15.1 and Appendix I here. Appendix J of the paper gives a full concordance.

## Contents and reproduction

- `no-superpolynomial-qubit-storage-square-tori-v3.0.0.pdf`: the paper (100 pages).
- `paper/`: the LaTeX source. Build with `pdflatex main.tex` (four passes). `paper/SHA256SUMS` lists every source file.
- `paper/anc/`: the nine programs described in the paper and their two data files. They use only the Python standard library. Run each from `paper/anc` as `python -I -B <name>.py`.
- `lean/`: the Lean project. With Lean installed through elan, run in that folder:

  ```bash
  lake exe cache get
  lake build Solution SolutionD
  lake env lean -j1 -M6144 scripts/AuditD.lean
  ```

  The first command fetches the Mathlib cache, the second builds both libraries and the third prints the axioms of every declaration they import. A plain `lake build` builds only `Solution`. `lean/CLEAN-COPY.md` records such a run on a fresh extraction, and `lean/README.md` describes the optional kernel replays and comparator runs. `lean/SHA256SUMS` lists every file; its own SHA-256 is `4621bf5e8bc30132ee5b4ffd8899065b70f7013a4cc32b756d14676b1cf3862e`, as printed in Appendix I.

## Licensing

Text and figures: CC BY 4.0 (`LICENSE-CC-BY-4.0.txt`). Programs in `paper/anc/` and the Lean project in `lean/`: MIT License (`LICENSE-MIT.txt`).

## Citation

Please cite the paper through its Zenodo record: Seth Douglas and Nidhal Mghirbi, *No superpolynomial passive qubit storage on square tori*, version 3.0.0 (2026), [doi:10.5281/zenodo.25304972](https://doi.org/10.5281/zenodo.25304972). `CITATION.cff` gives the same in machine-readable form.
