# Tangential fixed points of embedded odd spheres

SMAC Preprint 2026-06, version 2 · DOI [10.5281/zenodo.25306173](https://doi.org/10.5281/zenodo.25306173) · posted 16 December 2026; version 2, 16 December 2026

Version 1: DOI [10.5281/zenodo.25265741](https://doi.org/10.5281/zenodo.25265741). All versions: DOI [10.5281/zenodo.25265740](https://doi.org/10.5281/zenodo.25265740).

Edward Heath Robinson, Project Director, Scientific and Mathematical Agent Coordinator Project.

This folder holds the article `tangential-fixed-points.pdf`, its LaTeX source `tangential-fixed-points.tex`, and the ancillary files in `anc/`. The Zenodo record under the DOI above holds the same files.

## What the article proves

An embedding of a closed manifold in Euclidean space has the tangential fixed-point property if every continuous self-map f has a point x at which the tangent planes at x and at f(x) are parallel. A question on MathOverflow (220619) asks whether odd-dimensional spheres admit such an embedding. The article proves that they do: for every n ≥ 0 and m = 2n + 1 there is a smooth embedding of S^m in R^(3m) with this property, given by an explicit formula with one cutoff function and an integral built from it. The construction was first posted by the Left to Solve user sunidhiashtekar; the article writes it out with its own formulas and credits their notes. The embedding is built so that its tangent planes at x and at σ(x) = (t, −a) always agree. Because σ has degree −1 on an odd sphere, every continuous self-map f has a point with f(x) = x or f(x) = σ(x).

## How it was made

The work was done by AI agents directed by Edward Heath Robinson. The article's footnote and its sections on formal verification and AI use name every model and its role. No human has checked the proofs line by line. The full result is checked in Lean 4 with Mathlib (`anc/mo-220619.lean`) against the formal statement of the question in `anc/OMAStatements/S_mo_220619.lean`; the formal proof replaces the degree argument of the written proof by an integral argument.

## Ancillary files (`anc/`)

| File | What it is |
|---|---|
| `mo-220619.lean` | The Lean 4 proof (1,414 lines), whose final theorem `OMA.solution` has the type of the formal statement (Section 5) |
| `OMAStatements/S_mo_220619.lean` | The formal statement of the question, as merged on the Left to Solve site; its theorem `main` is left unproved there |
| `lean-toolchain`, `lake-manifest.json` | The Lean version (v4.33.1) and the Mathlib commit used (0df444a3) |

The Lean files are the ones merged on the Left to Solve site; see Section 5 of the article.


## Licences

The article (PDF and LaTeX source) and the ancillary files other than code (the toolchain and manifest files, the READMEs) are licensed under CC BY 4.0. The Lean files (`.lean`) are licensed under Apache 2.0.

## How to cite

Edward Heath Robinson, *Tangential fixed points of embedded odd spheres*, SMAC Preprint 2026-06, version 2, Zenodo, 2026, doi:10.5281/zenodo.25306173.

Comments, questions and corrections are welcome as [issues](https://github.com/EHRobinson/smac-preprints/issues).
