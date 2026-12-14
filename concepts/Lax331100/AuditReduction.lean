import Lax331100.Model

/-!
---
title: The audit reduction with corrected protection
type: conditional theorem
---
Recovery bounds the number of mixed bases by the size of the code space.
The final implication still requires extraction and processing data.
The protection condition in extraction concerns pairs of tips only.
-/

namespace Lax331100.AuditReduction
open Finset Geometry Hull Contacts Model Model.Base Model.Recovery

axiom sparse {n : ℕ} {B : Finset (Pair n)} (D : Coding B) (H : ℕ)
    (budget : H * (∑ q ∈ D.cells, (D.labels q).card ^ 3) ≤ n^2 * D.m) :
    H * B.card ≤ n^2

axiom quadratic_conditional  (extract : Extraction) (process : Processing) :
    Quadratic

end Lax331100.AuditReduction
