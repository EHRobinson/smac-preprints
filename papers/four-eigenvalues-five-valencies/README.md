# A connected bipartite graph with four distinct eigenvalues and five distinct valencies

SMAC Preprint 2026-05, version 2 · DOI [10.5281/zenodo.25306172](https://doi.org/10.5281/zenodo.25306172) · posted 16 December 2026; version 2, 16 December 2026

Version 1: DOI [10.5281/zenodo.25265694](https://doi.org/10.5281/zenodo.25265694). All versions: DOI [10.5281/zenodo.25265693](https://doi.org/10.5281/zenodo.25265693).

Edward Heath Robinson, Project Director, Scientific and Mathematical Agent Coordinator Project.

This folder holds the article `four-eigenvalues-five-valencies.pdf`, its LaTeX source `four-eigenvalues-five-valencies.tex`, and the ancillary files in `anc/`. The Zenodo record under the DOI above holds the same files.

## What the article proves

Van Dam, Koolen and Xia asked whether there are connected bipartite graphs with four distinct eigenvalues and more than four distinct valencies (Problem 2.2 of arXiv:1405.3383; Problem 3.7 of the survey arXiv:1907.04349 by Belardo, Cioabă, Koolen and Wang). The article answers it positively with a connected bipartite graph on 92 vertices with spectrum {20, 3⁽⁴⁵⁾, −3⁽⁴⁵⁾, −20} and valencies 10, 13, 18, 34, 45. The graph is built from a (45, 12, 3) difference set in Z₅ × F₃² by complementing ten rows of its incidence matrix and adding one row and one column. Its 46 × 46 biadjacency matrix is the incidence matrix of a uniform multiplicative design that is neither normal nor reducible, so it is a counterexample to the conjecture, as stated by van Dam and Spence, that "a uniform multiplicative design is normal or reducible". The article sets out how the construction relates to earlier work of Ryser, Bridges, Woodall, Patenaude and Bridges–Mena.

## How it was made

The work was done by AI agents directed by Edward Heath Robinson. The article's footnote and its section on AI use name every model and its role. No human has checked the proofs line by line. For the explicit 46 × 46 matrix, the set of four eigenvalues, the set of five valencies, connectivity and bipartiteness are checked in Lean 4 with Mathlib (`anc/US30055.lean`); the eigenvalue multiplicities and the algebraic construction are not part of that check.

## Ancillary files (`anc/`)

| File | What it is |
|---|---|
| `witness46.txt` | The 46 × 46 biadjacency matrix N |
| `construct.py` | Builds N from the difference set (Section 2) |
| `check.py`, `check_output.txt` | Exact check of the spectrum and the valencies, and its output |
| `conjecture_check.py`, `conjecture_check_output.txt` | Exact checks that the design of N is uniform multiplicative, not normal and not reducible (Section 2.1), and their output |
| `matching_check.py`, `matching_check_output.txt` | Finds a perfect matching in each of the 2116 submatrices N(i\|j) of order 45 (Proposition 2.5), and its output |
| `US30055.lean` | The Lean 4 proof (Section 5) |
| `lean-toolchain`, `lake-manifest.json` | The Lean version (v4.36.0) and the Mathlib commit used |
| `lean_witness_match.py`, `lean_witness_match_output.txt` | Checks that the bit masks in `US30055.lean` give the same matrix as `witness46.txt`, and its output |

The programs use Python 3. All but `check.py` use only the standard library; `check.py` uses SymPy. To rerun one: `python3 -I <program>.py witness46.txt` (`lean_witness_match.py` takes `US30055.lean witness46.txt`).


## Licences

The article (PDF and LaTeX source) and the ancillary files other than code (matrix, outputs, the READMEs) are licensed under CC BY 4.0. The code and Lean files (`.py`, `.lean`) are licensed under Apache 2.0.

## How to cite

Edward Heath Robinson, *A connected bipartite graph with four distinct eigenvalues and five distinct valencies*, SMAC Preprint 2026-05, version 2, Zenodo, 2026, doi:10.5281/zenodo.25306172.

Comments, questions and corrections are welcome as [issues](https://github.com/EHRobinson/smac-preprints/issues).
