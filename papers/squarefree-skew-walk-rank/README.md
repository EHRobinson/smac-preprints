# A square-free last invariant factor forces maximal binary rank of the skew-walk matrix

SMAC Preprint 2026-01, version 2 · DOI [10.5281/zenodo.25276490](https://doi.org/10.5281/zenodo.25276490) · posted 15 December 2026; version 2, 16 December 2026

Version 1: DOI [10.5281/zenodo.25265585](https://doi.org/10.5281/zenodo.25265585). All versions: DOI [10.5281/zenodo.25265584](https://doi.org/10.5281/zenodo.25265584).

Edward Heath Robinson, Project Director, Scientific and Mathematical Agent Coordinator Project.

Comments, questions and corrections are welcome as [issues](https://github.com/EHRobinson/smac-preprints/issues) in this repository.

This folder holds the paper `skew-walk-rank.pdf`, its LaTeX source `skew-walk-rank.tex`, and the ancillary files in `anc/`. The Zenodo record under the DOI above holds the same files.

## What the paper proves

Lin, Wang, Wang and Zhang (arXiv:2609.03428, Problem 1) asked whether the skew-walk matrix W of an oriented graph has binary rank ⌈n/2⌉ whenever W is nonsingular and its last invariant factor d_n is square-free. The answer is yes, and more generally rank₂ W = ⌈n/2⌉ whenever 4 ∤ d_n, for every integral skew-symmetric matrix with det W ≠ 0. This was first given with a complete proof, as far as we know, in a December 2026 comment by the GitHub user ckpxgfnksd-max on pull request 230807 of lefttosolve2/open-math-agents. The paper gives an explicit matrix proof from known ingredients and a Lean 4 formalization of the case of oriented graphs with square-free d_n. Section 7 of the paper sets out the credit in full.

## How it was made

The work was done by AI agents directed by Edward Heath Robinson. The paper's footnote and its section on AI use name every model and its role. No human has checked the proofs line by line. The Lean file proves the corollary for oriented graphs with square-free d_n, with d_n defined through the minors of W; Remark 3.2 of the paper explains why this agrees with the Smith-form definition, and that step is not formalized.

## Ancillary files (`anc/`)

| File | What it is |
|---|---|
| `squarefree-skew-walk-rank.lean` | Lean 4 + Mathlib (v4.33.1) proof of the corollary for oriented graphs; theorem `OMA.S_squarefree_skew_walk_rank.main` |
| `squarefree-skew-walk-rank.build-log.txt` | Build log: source hash, exit code, `#print axioms` output |
| `verify_squarefree_skew.py`, `verification-output.txt` | First verification program and its output |
| `referee_checks.py`, `referee-output.txt`, `referee-results.json` | Second verification program and its results |


To rerun the programs: `python3 verify_squarefree_skew.py` and `python3 referee_checks.py` (Python 3 with SymPy). To check the Lean file, build it in a Lean 4 project with Mathlib v4.33.1.

## Licences

The paper (PDF and LaTeX source) and the ancillary files other than code (logs, program outputs, job prompts) are licensed under CC BY 4.0. The Lean file and the programs (`.lean`, `.py`) are licensed under Apache 2.0.

## How to cite

Edward Heath Robinson, *A square-free last invariant factor forces maximal binary rank of the skew-walk matrix*, SMAC Preprint 2026-01, version 2, Zenodo, 2026, doi:10.5281/zenodo.25276490.
