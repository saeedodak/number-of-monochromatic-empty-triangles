import Lax331100.Geometry

/-!
---
title: A linear bound in the number of used sides and points for angular exceptions
type: theorem
---
At a center $p$, look at the rays to all other points in $U$. A slot
is a positive turn of less than half a circle between two rays of the
center's color, containing exactly one ray of the opposite color, whose
target lies strictly inside the fan triangle. A regular target is either
the middle of a slot or the shared end of two slots. We bound all other
ordered pairs, even counting the diagonal. Summing over both colors
eliminates the regional imbalance term.
-/

namespace Lax331100.Marks
open Finset Geometry

variable {n : ℕ} (S : Sample n) (U : Finset (Fin n))

def Slot (p x z r : Fin n) : Prop :=
  x ∈ S.part U (S.color p) ∧ r ∈ S.part U (S.color p) ∧ z ∈ S.part U (!S.color p) ∧
  0 < orient (S.pt p) (S.pt x) (S.pt r) ∧
  Inside (S.pt p) (S.pt x) (S.pt r) (S.pt z) ∧
  ∀ w ∈ U, 0 < orient (S.pt p) (S.pt x) (S.pt w) →
    0 < orient (S.pt p) (S.pt w) (S.pt r) → w = z

def Regular (p q : Fin n) : Prop :=
  (∃ x r, Slot S U p x q r) ∨
    ((∃ z r, Slot S U p q z r) ∧ (∃ x z, Slot S U p x z q))

noncomputable def exceptions (p : Fin n) := by
  classical
  exact U.filter (fun q => ¬Regular S U p q)

axiom angular_exceptions (hU : S.ClosedUnderTriangles U) :
    ∑ p ∈ U, (exceptions S U p).card ≤ 12 * (S.sides.card + U.card)

end Lax331100.Marks
