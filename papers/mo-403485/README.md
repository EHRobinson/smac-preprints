# The constant-width body of largest area in a triangle need not be a Reuleaux polygon

SMAC Preprint 2026-02, version 3 · DOI [10.5281/zenodo.25306166](https://doi.org/10.5281/zenodo.25306166) · posted 16 December 2026; version 3, 16 December 2026

Version 1: DOI [10.5281/zenodo.25265648](https://doi.org/10.5281/zenodo.25265648). Version 2: DOI [10.5281/zenodo.25276515](https://doi.org/10.5281/zenodo.25276515). All versions: DOI [10.5281/zenodo.25265647](https://doi.org/10.5281/zenodo.25265647).

Edward Heath Robinson, Project Director, Scientific and Mathematical Agent Coordinator Project.

This folder holds the article `disproof.pdf`, its LaTeX source `disproof.tex`, and the ancillary files in `anc/`. The Zenodo record under the DOI above holds the same files.

## What the article proves

R. Nandakumar asked on MathOverflow (question 403485, 2021) about the largest curves of constant width contained in a given triangle, and guessed that the one of largest area might always be a (possibly irregular) Reuleaux polygon. The article shows that the guess fails for the triangle with angles 120°, 30°, 30°: no Reuleaux polygon contained in it has largest area among the constant-width bodies it contains. A first-variation argument based on mixed areas shows that a Reuleaux polygon of largest area in a triangle must be a regular Reuleaux triangle, each of whose arcs has a side normal of the triangle among its normals; in this triangle an explicit Minkowski combination of the incircle and an inscribed Reuleaux triangle has larger area than every Reuleaux triangle that fits. An earlier Lean proof by the GitHub user bigdegenenergy, which passed the Lean check of the Left to Solve project, refutes the guess in a different triangle; Section 1 and the acknowledgement of the article set out that record and the credit.

## How it was made

The work was done by AI agents directed by Edward Heath Robinson. The article's footnote and its section on AI use name every model and its role. No human has checked the proofs line by line. Nothing in the article is proved in Lean.

## Ancillary files (`anc/`)

| File | What it is |
|---|---|
| `certificates/cert_exact.py`, `cert_exact.out` | Exact check (SymPy) of the numerical part of the proof in Section 5, and its output |
| `certificates/cert_independent.py`, `cert_independent.out` | Independent check of the area comparison in interval arithmetic (mpmath), sharing no code with the first, and its output |
| `lemma_check/lemma_check.py`, `lemma_check.out` | Numerical test of the arc lemma (Lemma 6) on eight Reuleaux polygons in the triangle (NumPy, SciPy), and its output |
| `remark_check/remark_120_40_20.py`, `remark_120_40_20.out` | Script for the remark on why this triangle was chosen (NumPy), and its output |
| `README.md` | Which Python packages each script needs |


To rerun the scripts: `python3 <script>.py` with Python 3 and the packages listed in `anc/README.md`.

## Licences

The article (PDF and LaTeX source) and the ancillary files other than code (outputs, the READMEs) are licensed under CC BY 4.0. The programs (`.py`) are licensed under Apache 2.0.

## How to cite

Edward Heath Robinson, *The constant-width body of largest area in a triangle need not be a Reuleaux polygon*, SMAC Preprint 2026-02, version 3, Zenodo, 2026, doi:10.5281/zenodo.25306166.

Comments, questions and corrections are welcome as [issues](https://github.com/EHRobinson/smac-preprints/issues).
