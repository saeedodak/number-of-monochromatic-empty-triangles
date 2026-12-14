import Lax331100.Geometry

/-!
---
title: Discrepancy bound for a convex region
type: theorem
---
Let $U$ include every sample point interior to a triangle of its points.
For either color let $m$ be its population in $U$ and $l$ the other
population. If $B$ distinct sides occur in empty monochromatic triangles
of the full sample, then $m^2 \le 2 B + m(l+2)$. In particular,
if $m$ is a majority this says $m(m-l-2)\le 2B$.
-/

namespace Lax331100.Fan
open Geometry

axiom discrepancy {n : ℕ} (S : Sample n) (U : Finset (Fin n)) (b : Bool)
    (hU : S.ClosedUnderTriangles U) :
    (S.part U b).card ^ 2 ≤ 2 * S.sides.card +
      (S.part U b).card * ((S.part U (!b)).card + 2)

end Lax331100.Fan
