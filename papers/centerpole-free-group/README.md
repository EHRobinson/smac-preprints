# The two-colour centerpole number c⁰₂ of the free group of rank two is four

SMAC Preprint 2026-03, version 2 · DOI [10.5281/zenodo.25306168](https://doi.org/10.5281/zenodo.25306168) · posted 16 December 2026; version 2, 16 December 2026

Version 1: DOI [10.5281/zenodo.25265666](https://doi.org/10.5281/zenodo.25265666). All versions: DOI [10.5281/zenodo.25265665](https://doi.org/10.5281/zenodo.25265665).

Edward Heath Robinson, Project Director, Scientific and Mathematical Agent Coordinator Project.

This folder holds the article `centerpole-free-group.pdf`, its LaTeX source `centerpole-free-group.tex`, and the ancillary files in `anc/`. The Zenodo record under the DOI above holds the same files.

## What the article proves

For an element c of the free group F₂ = F(a, b), let s_c(x) = cx⁻¹c. Banakh's centerpole number c⁰₂(F₂) is the least size of a set C of elements of F₂ such that every 2-colouring of F₂ has an infinite monochromatic set A with s_c(A) = A for some c in C. Banakh's 2011 survey (arXiv:1111.1015) states c⁰₂(F₂) ≤ 4 and asks, as Problem 11.5, whether c⁰₂(F₂) equals 4, 3 or 2. The article shows that c⁰₂(F₂) = 4. The upper bound is not new: the article gives a self-contained proof that the set {1, a, b, ab} suffices, and Section 5 sets out the credit to Gryshko and to Gryshko and Khelif. The lower bound is new as far as we know: for every set of at most three centres the article constructs a 2-colouring in which each centre has only finitely many monochromatic symmetric pairs, using a root-closure property derived from the W-cycles theorem of Louder and Wilton.

## How it was made

The work was done by AI agents directed by Edward Heath Robinson. The article's footnote and its section on AI use name every model and its role. No human has checked the proofs line by line. Nothing in the article is proved in Lean.

## Ancillary files (`anc/`)

| File | What it is |
|---|---|
| `gap_ub_check.py`, `gap-ub-checks.txt` | Finite checks of the upper-bound construction (Section 3), and their output |
| `gap-lw-check.py`, `gap-lw-check.txt` | Random-instance test of the root-closure lemma of Section 4, and its output |
| `referee_checks.py`, `referee_checks.txt` | Exhaustive small-word checks written by the first Codex referee, and their output |

The programs use only the Python standard library. To rerun one: `python3 <program>.py`.


## Licences

The article (PDF and LaTeX source) and the ancillary files other than code (outputs, the READMEs) are licensed under CC BY 4.0. The programs (`.py`) are licensed under Apache 2.0.

## How to cite

Edward Heath Robinson, *The two-colour centerpole number c⁰₂ of the free group of rank two is four*, SMAC Preprint 2026-03, version 2, Zenodo, 2026, doi:10.5281/zenodo.25306168.

Comments, questions and corrections are welcome as [issues](https://github.com/EHRobinson/smac-preprints/issues).
