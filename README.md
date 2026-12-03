# Alon–Kim hypergraph edge coloring in Lean

This Lean 4 project formalizes an asymptotic edge-coloring bound for t-simple, k-uniform finite multihypergraphs. Parallel edges have distinct indices and count with multiplicity in the degree and codegree. For each $1 \le t \le k$ and each $\varepsilon>0$, the bound is $(t-1+1/t+\varepsilon)D$ colors whenever $D$ is a sufficiently large upper bound on the maximum degree.

The main theorem is `AlonKim.Analysis.theoremOneOne` in [Main.lean](Analysis/AlonKimAnalysis/Main.lean). [RealMain.lean](Analysis/AlonKimAnalysis/RealMain.lean) states the full quantifiers and the real-valued bound. The analysis library also supplies the ordinary edge-coloring result used in the reduction. Its verified Kahn interface is in [KahnVerified.lean](Analysis/AlonKimAnalysis/KahnVerified.lean).

## Build and verify

Both packages use Lean v4.33.1. The root package uses Lean's bundled libraries. Run from the repository root.

```sh
lake build
lake env lean --trust=0 Audit.lean
```

The `Analysis` subproject depends on the root package and Mathlib v4.33.1. It records exact dependency revisions in [its Lake manifest](Analysis/lake-manifest.json). Run from the repository root.

```sh
cd Analysis
lake build
lake env lean --trust=0 Audit.lean
```

The analysis audit prints the axiom dependencies of the main theorem and key supporting lemmas. The main theorem uses the three standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. Initial dependency retrieval requires network access. The Brouwer fixed-point proof is included with its [upstream attribution](Analysis/Vendor/Brouwer/README.md) and [MIT license](Analysis/Vendor/Brouwer/LICENSE).
