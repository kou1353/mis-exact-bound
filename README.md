# Deterministic Maximum Independent Set in $O^*(1.19949^n)$ Time and Polynomial Space

A self-contained mathematical proof, LaTeX manuscript, exact integer-arithmetic verifier, exhaustive graph-audit harness, and Lean 4.35.0 formalization showing that **the independence number $\alpha(G)$ and a maximum independent set of an arbitrary $n$-vertex simple undirected graph can be computed deterministically in $O^*((119949/100000)^n) = O^*(1.19949^n)$ time and polynomial space**.

## Result & Context

| Bound (Polynomial Space) | Reference | Notes |
|---|---|---|
| $O^*(1.2600^n)$ | Tarjan & Trojanowski (1977) | Early recursive case analysis |
| $O^*(1.2202^n)$ | Fomin, Grandoni & Kratsch (2009) | Measure & Conquer degree weighting |
| $O^*(1.2132^n)$ | Kneis, Langer & Rossmanith (2009) | Satellite branching & reductions |
| $O^*(1.1996^n)$ | Xiao & Nagamochi (2013/2017), [arXiv:1312.6260](https://arxiv.org/abs/1312.6260) | Published headline $1.1996$ (internal base $1.19951$) |
| **$O^*(1.19949^n)$** | **This repository** | Exact base $119949/100000$; improves headline by $11/100000$ and internal base by $2/100000$, with unconditional cubic girth-5 reconstruction |

## Core Ideas

1. **Five-stage grouped $8$-regular exclusions (Top layer, $\Delta = 8$):** In connected $8$-regular short-edge-free components, postponing simplifications along the exclusion branch and grouping up to five consecutive vertex exclusions with an exact rational allowance sequence $(F_0,\dots,F_5) = (100000,99740,99787,99844,99914,100000)/100000$ amortizes the tight all-degree-$8$ bottleneck and certifies base $119949/100000$.
2. **Self-contained intermediate layers ($\Delta \le 7, 6, 5, 4$):** Audits and replaces minor printed-coefficient defects in the historical degree-$7$ and degree-$5$ tables with exact rational weights and outward-directed integer root enclosures (zero floating-point arithmetic).
3. **Unconditional cubic girth-5 reconstruction ($\Delta = 3$):** Because Issac & Jaiswal withdrew [arXiv:1308.1351](https://arxiv.org/abs/1308.1351) in 2022 due to a case-analysis error, we independently reconstruct the girth-five cubic layer inside our own weighted measure—exhausting all six pentagon–hexagon intersection orientations, the disjoint case, and a $24$-vertex overlap exception—while certifying girth $\ge 6$ via $2{,}038$ radial patterns compressed to $7$ minimal triples.

## Files

- [`paper.tex`](paper.tex) — Publication-ready LaTeX manuscript with full theorem statements, certified weight tables, TikZ diagram of the 5-stage regular grouping, and verification summary.
- [`proof.md`](proof.md) — Complete 2,788-line technical proof and full Python + Lean 4.35.0 verification transcripts.
- [`verify_bounds.py`](verify_bounds.py) (+ 13 supporting `.py` modules) — Zero-dependency Python 3.10+ exact integer verifier and independent graph-audit harness (auditing $266{,}110$ recursive solver calls across all $33{,}868$ labeled simple graphs through $n=6$, $4{,}000$ seeded larger graphs, and $128$ girth-5 cubic graphs).
- [`lean/`](lean/) — Lean 4.35.0 formalization across 8 modules (`DegreeEight`, `Enclosures`, `Reductions`, `DegreeSeven`, `DegreeSix`, `DegreeFive`, `LowerAudit`, `Pentagons`): **90 checked theorem axiom reports**, zero `sorry`, standard axioms only (`propext`, `Quot.sound`, `Classical.choice`).

## Reproducing the Verification

### Python exact arithmetic & exhaustive graph audit
```bash
python3 verify_bounds.py
```

### Lean 4.35.0 formalization
```bash
cd lean
lake build
```
