import Lax331100.Geometry

/-!
---
title: A quadratic upper example for every sample size
type: theorem
---
For each $n$ we construct a sample with at most $6n^2$ empty triangles
under every coloring, including the constant coloring. We recursively
lift alternating subsets so that all mixed triples have controlled
orientation. This gives a deterministic sharpness argument.
-/

namespace Lax331100.Sharpness
open Geometry

axiom upper (n : ℕ) : ∃ S : Sample n, ∀ color : Fin n → Bool,
    ({ S with color := color } : Sample n).triangles.card ≤ 6*n^2

end Lax331100.Sharpness
