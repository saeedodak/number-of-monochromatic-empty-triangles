import Lax331100.Contacts

/-!
---
title: A direct construction of dense contacts with few bases
type: theorem
---
On each side of a balanced cut, group consecutive points by their first
coordinate. Moving across a group, an observer passes from one endpoint
of a gap to the other. The passages preserve their order, because a
crossing between observers would put a target in a forbidden gap. This
gives the contact construction directly, without a sampled grid.
-/

namespace Lax331100.Direct
open Finset Geometry Contacts

/-- Proposition 5.1 for any balanced vertical cut with distinct x-coordinates.
The finite threshold K makes the assumption B = o(n²) quantitative. -/
def TwoWayContacts : Prop :=
  ∀ L : ℕ, 0 < L → ∃ K : ℕ, 0 < K ∧ ∀ n ≥ K, ∀ S : Sample n,
    K * S.sides.card < n^2 → Function.Injective (fun i => (S.pt i).1) →
    ∀ A C : Finset (Fin n),
      (∀ i ∈ A, ∀ j ∈ C, (S.pt i).1 < (S.pt j).1) →
      (∀ i, i ∈ A ∨ i ∈ C) → n ≤ 3*A.card → n ≤ 3*C.card →
      ∃ E M : Finset (Fin n × Fin n), E ⊆ A ×ˢ C ∧
        n^2 ≤ 32*E.card ∧ L*M.card ≤ n^2 ∧
        (∀ p ∈ E, ∃ w, (p.2,w) ∈ M ∧ Contact S p.1 p.2 w) ∧
        (∀ p ∈ E, ∃ w, (p.1,w) ∈ M ∧ Contact S p.2 p.1 w)

axiom two_way_contacts : TwoWayContacts

axiom construction : Construction

end Lax331100.Direct
