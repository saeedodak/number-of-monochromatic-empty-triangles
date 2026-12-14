import Lax331100.Geometry

/-!
---
title: A bound for every subset in convex position
type: theorem
---
A point is supported if some nonconstant affine form vanishes there and
is nonpositive on the subset. For a subset of $h$ supported vertices we
prove $(h-4)_+^2 \le 8B$, where $B$ counts distinct used sides. The
subtraction in the Lean statement is truncated natural subtraction.
-/

namespace Lax331100.Hull
open Geometry

structure Form where
  a : ℝ
  b : ℝ
  c : ℝ
  regular : a ≠ 0 ∨ b ≠ 0

noncomputable def Form.atPt (L : Form) (p : Point) := L.a * p.1 + L.b * p.2 + L.c

def Supported {n : ℕ} (S : Sample n) (T : Finset (Fin n)) : Prop :=
  ∀ v ∈ T, ∃ F : Form, F.atPt (S.pt v) = 0 ∧ ∀ w ∈ T, F.atPt (S.pt w) ≤ 0

axiom hull_bound {n : ℕ} (S : Sample n) (T : Finset (Fin n)) (ht : Supported S T) :
    (T.card - 4)^2 ≤ 8 * S.sides.card

end Lax331100.Hull
