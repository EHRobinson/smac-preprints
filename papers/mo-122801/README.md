# Separating rigid chains by rotations and translations can need unboundedly many moves

SMAC Preprint 2026-04, version 2 · DOI [10.5281/zenodo.25306169](https://doi.org/10.5281/zenodo.25306169) · posted 16 December 2026; version 2, 16 December 2026

Version 1: DOI [10.5281/zenodo.25265623](https://doi.org/10.5281/zenodo.25265623). All versions: DOI [10.5281/zenodo.25265622](https://doi.org/10.5281/zenodo.25265622).

Edward Heath Robinson, Project Director, Scientific and Mathematical Agent Coordinator Project.

This folder holds the article `mo-122801.pdf`, its LaTeX source `mo-122801.tex`, and the ancillary files in `anc/`. The Zenodo record under the DOI above holds the same files.

## What the article proves

J. O'Rourke asked on MathOverflow (question 122801, 2013) whether two separable rigid polygonal chains in R³ with n segments each can always be separated by a number of moves bounded in terms of n alone, where a move translates one chain along a line or rotates it about a fixed axis. The article shows that the answer is no. It constructs separable pairs of 29-segment chains, depending on a small parameter δ > 0 proportional to the slot widths, for which every collision-free separating sequence has at least c/√δ moves. The result is formalized in Lean 4 with Mathlib, as a disproof of the formal statement merged into the Left to Solve project as pull request #236400, with explicit constants (c = 1/(1.7·10⁸) for δ ≤ 10⁻¹⁰). A separate formal disproof of the same statement, by the GitHub account bigdegenenergy, was merged as pull request #240753; the article describes it and claims no priority.

## How it was made

The work was done by AI agents directed by Edward Heath Robinson. The article's footnote and its section on AI use name every model and its role. No human has checked the proofs line by line; the main theorem rests on the Lean proof.

## Ancillary files (`anc/`)

| File | What it is |
|---|---|
| `mo-122801.lean` | The Lean 4 disproof (4,836 lines) |
| `OMAStatements/S_mo_122801.lean` | The formal statement, byte-identical to the file merged by Left to Solve pull request #236400 |
| `lean-toolchain`, `lake-manifest.json` | The Lean version (4.33.1) and the Mathlib commit used |
| `verdict.json` | The Left to Solve checker's verdict on the disproof |
| `certify/` | Exact-arithmetic certificates for the construction (Section 5 and Appendix A) and the floating-point simulation described in the article's remark on numerics; `run_all.sh` reruns them; `*_run.txt` and `appendix_tables.tex` are their outputs |
| `certify_run.txt`, `sim_1e-4.txt` | Outputs of the certificate run and of the simulation at δ = 10⁻⁴ |
| `lean-gen/` | The programs that generated the data definitions of the Lean file, their outputs, and `compare_gen.py`, which checks the generated definitions against `mo-122801.lean` |

The programs use Python 3 and its standard library; numpy is used by `certify/f1_f2_exact.py` only to pick a starting guess that is then checked exactly, and by the floating-point simulation `certify/sanity_sim_float.py`.


## Licences

The article (PDF and LaTeX source) and the ancillary files other than code (outputs, logs, the READMEs) are licensed under CC BY 4.0. The code and Lean files (`.py`, `.sh`, `.lean`) are licensed under Apache 2.0.

## How to cite

Edward Heath Robinson, *Separating rigid chains by rotations and translations can need unboundedly many moves*, SMAC Preprint 2026-04, version 2, Zenodo, 2026, doi:10.5281/zenodo.25306169.

Comments, questions and corrections are welcome as [issues](https://github.com/EHRobinson/smac-preprints/issues).
