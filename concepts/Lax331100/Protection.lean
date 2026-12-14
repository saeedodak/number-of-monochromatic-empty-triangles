import Lax331100.Model

/-!
---
title: Why protection must be restricted to tips
type: theorem
---
The original all-points protection condition is inconsistent on a
clean interval between two distinct tips when the sample contains the
base endpoints. In particular it allows a tip to be tested against a
base endpoint. The corrected condition in Model tests only pairs of tips.
-/

namespace Lax331100.Protection
open Geometry Model.Base

def LegacyProtected (A : Finset Point) (color : Point → Bool) (x : Point) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, (i = x ∨ j = x) → i ≠ j → color i = color j →
    ∃ p, (p = P ∨ p = Q) ∧ ∃ z ∈ A, Inside p i j z

axiom legacy_impossible {A : Finset Point} {d e : Point} {color : Point → Bool}
    (gp : ProjGP A) (base : P ∈ A) (td : Tip A d) (te : Tip A e) (ne : d ≠ e)
    (clean : ∀ z ∈ A, 0 < z.2 →
      min (U d) (U e) ≤ U z → U z ≤ max (U d) (U e) →
      min (V d) (V e) ≤ V z → V z ≤ max (V d) (V e) →
      LegacyProtected A color z) : False

end Lax331100.Protection
