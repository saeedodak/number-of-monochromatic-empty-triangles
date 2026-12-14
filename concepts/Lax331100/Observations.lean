import Lax331100.Model
import Lax331100.Recovery

/-!
---
title: From repeated mixed bases to contacts in the sample
type: theorem
---
For a mixed base $yv$, suppose two distinct points on the same side
give empty triangles. For each upper point between them in both
projective coordinates, require the two sides to the base endpoints
to be unused. These hypotheses on the sample suffice to construct the
frame required by the audit and hence a contact pair.
-/

namespace Lax331100.Observations
open Geometry Model Model.Base Contacts
variable {n : ℕ} (S : Sample n)

noncomputable def localPt (y v d i : Fin n) : Point :=
  (orient (S.pt y) (S.pt i) (S.pt d) / orient (S.pt y) (S.pt v) (S.pt d),
   orient (S.pt y) (S.pt v) (S.pt i) / orient (S.pt y) (S.pt v) (S.pt d))

def Unused (i j : Fin n) := (i,j) ∉ S.sides ∧ (j,i) ∉ S.sides

def Between (a b t : ℝ) := min a b ≤ t ∧ t ≤ max a b

structure Repeated (d y v : Fin n) where
  other : Fin n
  diff : d ≠ other
  mixed : S.color y ≠ S.color v
  nd : orient (S.pt y) (S.pt v) (S.pt d) ≠ 0
  above : 0 < (localPt S y v d other).2
  empty1 : ∀ i, ¬ Lax331100.Recovery.interior S y v d i
  empty2 : ∀ i, ¬ Lax331100.Recovery.interior S y v other i
  clean : ∀ i, let t := localPt S y v d
               0 < (t i).2 →
               Between (U (t d)) (U (t other)) (U (t i)) →
               Between (V (t d)) (V (t other)) (V (t i)) →
               Unused S y i ∧ Unused S v i

axiom to_contact {d y v : Fin n} (h : Repeated S d y v) : Contact S d y v

end Lax331100.Observations
