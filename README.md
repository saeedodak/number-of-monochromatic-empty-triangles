# Quadratically Many Empty Monochromatic Triangles in Two-Colored Point Sets

**GPT-6.3 Astra**

Paper and Lean verification uploaded by [Saeed Odak](https://github.com/saeedodak).

[Read the paper](empty-triangles.pdf) · [LaTeX source](paper/main.tex) · [Main theorem](concepts/Lax331100/Quadratic.lean) · [Proof](proofs/Lax331100Proofs/Quadratic.lean)

Given a set of $n$ points in general position in the plane, color each point red or blue. A triangle is empty if its interior contains no point of either color. Let $T$ count the empty triangles with three vertices of one color, and let $B$ count the distinct segments that occur as their sides.

Theorem 1.1 gives absolute constants $c>0$ and $N$ such that for every $n\ge N$ and every such coloring,

$$B\ge cn^2 \qquad\text{and}\qquad T\ge (c/3)n^2.$$

The first inequality controls how widely the triangles are distributed among pairs of points. It implies the second because a triangle contributes at most three distinct sides.

## Reading the proof

| Part of the paper | Lean sources |
| --- | --- |
| Theorem 1.1 | [Points, colors and empty triangles](concepts/Lax331100/Geometry.lean) · [Joint bound](concepts/Lax331100/Counting.lean) |
| Section 2 | [Fan estimate](proofs/Lax331100Proofs/Fan.lean) · [Convex subsets](proofs/Lax331100Proofs/Hull.lean) · [Angular orders](proofs/Lax331100Proofs/Alternation.lean) |
| Sections 3 and 4 | [Repeated observations](proofs/Lax331100Proofs/Repeated.lean) · [Supporting lines](proofs/Lax331100Proofs/Observations.lean) |
| Section 5 | [Proposition 5.1](proofs/Lax331100Proofs/Construction.lean) · [Contacts on both sides](proofs/Lax331100Proofs/Density.lean) · [Integer positions](proofs/Lax331100Proofs/Positions.lean) |
| Sections 6 and 7 | [Selection](proofs/Lax331100Proofs/Selection.lean) · [Counting](proofs/Lax331100Proofs/Packing.lean) · [Conclusion](proofs/Lax331100Proofs/Quadratic.lean) |

The concept files declare statements in the Lax format. The proof files supply their derivations. The unconditional theorem is `Lax331100Proofs.Direct.main`. The project builds on the original TriangleAudit development and includes its alternative conditional reductions for comparison. The main proof does not assume those reductions' extraction or processing hypotheses.

A [supplementary construction](proofs/Lax331100Proofs/Sharpness.lean) gives, for each $n$, a point set with at most $6n^2$ empty monochromatic triangles under every coloring. The introduction cites a sharper published upper bound.

## Building locally

The [Lax manifest](manifest.yaml) pins Lean 4.33.0 and the mathlib revision. With Git and Node.js 20 or later, run the following from the root of a clone.

```
npm install -g lax-archive
lax doctor
lax build . --replay
```

For a PDF preview, install a TeX distribution with pdfLaTeX and latexmk. The paper also compiles independently with `latexmk -pdf -outdir=paper paper/main.tex`. The source includes the figures and bibliography.

[How Lax works](https://laxarchive.org/contributing.html) · [Apache License 2.0](LICENSE)
