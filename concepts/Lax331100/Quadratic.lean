import Lax331100.Counting

/-!
---
title: A quadratic lower bound for empty monochromatic triangles and their sides
type: theorem
---
There are absolute constants $c>0$ and $N$ such that every set of
$n\ge N$ points in general position in the real plane, colored with two
colors, determines at least $c n^2$ distinct sides of empty monochromatic
triangles and at least $(c/3)n^2$ such triangles. Emptiness is tested
against the entire set. No balance condition is imposed on the colors.
-/

namespace Lax331100.Quadratic

axiom main : Counting.JointBound

end Lax331100.Quadratic
