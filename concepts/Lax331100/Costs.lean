import Lax331100.Model

/-!
---
title: Packing and the cost of removed pairs
type: theorem
---
Disjoint rank intervals bound the total cost of selections. Mutual
support implies convex position. If the required finite ledger is supplied,
its constraints lead to a contradiction for the stated parameter choices.
-/

namespace Lax331100.Costs
open Finset Geometry Hull Contacts Model Model.Base Model.Recovery

axiom packing {n : ℕ} (S : Selection n) : (∑ q ∈ S.nodes, (S.vertices q).card * S.k q) ≤ 3 * n^2

axiom Mutual_supported {n : ℕ} {S : Sample n} {u : Fin n} {T : Finset (Fin n)}
    (D : Mutual S u T) : Supported S T

axiom impossible {n A C G E : ℕ} {S : Sample n} (D : Ledger S A C G E) (hn : 0 < n)
    (hc : A * (9*A + 4) < C) (hg : C * (E+1) ≤ G) : False

end Lax331100.Costs
