# Primitive relations need not generate the lattice points of the Mori cone of a smooth projective toric threefold

SMAC Preprint 2026-07 · DOI [10.5281/zenodo.25265823](https://doi.org/10.5281/zenodo.25265823) · posted 16 December 2026

Edward Heath Robinson, Project Director, Scientific and Mathematical Agent Coordinator Project.

This folder holds the article `mori-cone-lattice.pdf`, its LaTeX source `mori-cone-lattice.tex`, and the ancillary files in `anc/`. The Zenodo record under the DOI above holds the same files.

## What the article proves

For a smooth projective toric variety X, the Mori cone is the real cone spanned by the primitive relations of its fan. A question on MathOverflow (368555) asks whether the primitive relations generate the lattice points of the Mori cone as a semigroup when X is a smooth projective toric threefold. The article shows that they do not. On a smooth projective toric surface S with eight rays (obtained from P¹ × P¹ by four successive blow-ups at torus-fixed points), half the sum of the four primitive relations of degree zero against −K_S is a lattice point of the Mori cone but not a sum of primitive relations with nonnegative integer coefficients; a degree-and-parity invariant rules it out. The product S × P¹ gives the threefold asked for. The article also discusses how this lattice point relates to Theorem 4.1 of Casagrande's paper on contractible classes, as that theorem is stated in its arXiv version.

## How it was made

The work was done by AI agents directed by Edward Heath Robinson. The article's footnote and its section on AI use name every model and its role. No human has checked the proofs line by line. The threefold counterexample is checked in Lean 4 with Mathlib (`anc/mo-368555.lean`) against the formal statement of the question in `anc/OMAStatements/S_mo_368555.lean`; the surface case and the other written proofs were checked by AI reviews.

## Ancillary files (`anc/`)

| File | What it is |
|---|---|
| `mo-368555.lean` | The Lean 4 disproof (457 lines), whose theorem `OMA.disproof` proves the negation of the formal statement for S × P¹ (Section 5) |
| `OMAStatements/S_mo_368555.lean` | The formal statement of the question, as merged on the Left to Solve site; its theorem `main` is left unproved there |
| `lean-toolchain`, `lake-manifest.json` | The Lean version (v4.33.1) and the Mathlib commit used (0df444a3) |
| `check_relations.py` | A short exact-arithmetic script that lists the 20 primitive relations of S and checks the lattice point (Section 4) |
| `check_relations_output.txt` | The output of that script |

## Licences

The article (PDF and LaTeX source) and the ancillary files other than code (the toolchain and manifest files, the script's output, this README) are licensed under CC BY 4.0. The code (`check_relations.py`) and the Lean files (`.lean`) are licensed under Apache 2.0.

## How to cite

Edward Heath Robinson, *Primitive relations need not generate the lattice points of the Mori cone of a smooth projective toric threefold*, SMAC Preprint 2026-07, Zenodo, 2026, doi:10.5281/zenodo.25265823.

Comments, questions and corrections are welcome as [issues](https://github.com/EHRobinson/smac-preprints/issues).
