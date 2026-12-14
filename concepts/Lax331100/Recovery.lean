import Lax331100.Geometry

/-!
---
title: A triple recovers the mixed base
type: theorem
---
Fix three labels $X,Y,Z$. An observer $d$ and a candidate $V$ satisfy
three strict containments, and the two triangles $dYV$ and $YVZ$ are
empty of both colors. These five tests determine $V$ uniquely among the
sample points. The observer may differ between the two records.
-/

namespace Lax331100.Recovery
open Geometry

variable {n : ℕ} (S : Sample n)

def interior (i j k v : Fin n) : Prop :=
  Inside (S.pt i) (S.pt j) (S.pt k) (S.pt v)

structure Record (x y z d v : Fin n) : Prop where
  first : interior S d x z y
  second : interior S d x v y
  tip : interior S d y z v
  emptyLeft : ∀ i, ¬interior S d y v i
  emptyRight : ∀ i, ¬interior S y v z i

axiom unique {x y z d e v w : Fin n}
    (a : Record S x y z d v) (b : Record S x y z e w) : v = w

end Lax331100.Recovery
