# No connected well-ve-covered graph of minimum degree at least two has girth eight

SMAC Preprint 2026-08 · DOI [10.5281/zenodo.25265801](https://doi.org/10.5281/zenodo.25265801) · posted 16 December 2026

Edward Heath Robinson, Project Director, Scientific and Mathematical Agent Coordinator Project.

This folder holds the article `well-ve-covered-girth-eight.pdf`, its LaTeX source `well-ve-covered-girth-eight.tex`, and the ancillary files in `anc/`. The Zenodo record under the DOI above holds the same files.

## What the article proves

A graph is well-ve-covered if all its minimal independent vertex-edge dominating sets have the same size. Büyükçolak and Kuenzel (arXiv:2612.08962) proved that a connected well-ve-covered graph with minimum degree at least two has girth at most nine, with equality only for the nine-cycle C₉, and conjectured that girth eight does not occur (their Conjecture 5.5). The article proves that every connected well-ve-covered graph with minimum degree at least two and girth at least eight is isomorphic to C₉, so the conjecture holds. Proofs of the conjecture were made public by others before this article; the article credits the nine known to us and claims no priority.

## How it was made

The work was done by AI agents directed by Edward Heath Robinson. The article's footnote and its section on AI use name the models and their roles. No human has checked the proofs line by line. The statement that girth eight does not occur is proved in Lean 4 with Mathlib (`anc/well-ve-covered-girth-eight.lean`, theorem `main`); the conclusion G ≅ C₉ is not part of the Lean file.

## Ancillary files (`anc/`)

| File | What it is |
|---|---|
| `well-ve-covered-girth-eight.lean` | The Lean 4 proof that no connected well-ve-covered graph with minimum degree at least two has girth eight (Section 7) |
| `lean-toolchain` | The Lean version (v4.33.1); the Mathlib commit is given in Section 7 |
| `vecheck.cpp` | Enumerates the minimal independent ve-dominating sets of a graph (Section 6) |
| `vecheck-selftest.txt` | Output of `vecheck --selftest`: comparison with direct subset enumeration on all labelled graphs with at most six vertices |
| `exhaustive.py`, `experiments.py` | Generate all connected graphs with minimum degree at least two and girth eight on at most N vertices and check each with `vecheck` (Section 6) |
| `exhaustive_21.jsonl.gz`, `exhaustive_21_summary.json` | Per-graph results and counts for N = 21 (24,686 graphs) |
| `independent_check.cpp`, `independent_suite.py` | The separate check of Section 6: enumerates all independent sets without pruning, on all graphs with minimum degree at least two and girth at least eight on at most 16 vertices and on targeted test graphs |
| `independent-summary.json` | Output summary of `independent_suite.py` (written by it as `summary.json`) |

The programs use C++17 and Python 3 with the standard library only. To rerun: `g++ -O2 -std=c++17 -o vecheck vecheck.cpp`, then `python3 exhaustive.py 21` (writes `exhaustive_21.jsonl` and `exhaustive_21_summary.json`); `g++ -O2 -std=c++17 -o independent_check independent_check.cpp`, then `python3 independent_suite.py --order 16`.

## Licences

The article (PDF and LaTeX source) and the ancillary files other than code (outputs, data, the README) are licensed under CC BY 4.0. The code and Lean file (`.cpp`, `.py`, `.lean`) are licensed under Apache 2.0.

## How to cite

Edward Heath Robinson, *No connected well-ve-covered graph of minimum degree at least two has girth eight*, SMAC Preprint 2026-08, Zenodo, 2026, doi:10.5281/zenodo.25265801.

Comments, questions and corrections are welcome as [issues](https://github.com/EHRobinson/smac-preprints/issues).
