import Lax331100.Model

/-!
---
title: Rank excursions for swaps and strips
type: theorem
---
An excursion of height $2L$ forces at least $L^2$ events in the lower
band. The hypotheses describe either an abstract sweep, adjacent swaps,
or the crossing lists of a strip of straight lines.
-/

namespace Lax331100.Excursions
open Finset Geometry Hull Contacts Model Model.Base Model.Recovery

axiom excursion {α : Type} {N : ℕ} (S : Sweep α N) (v : α) (b : ℤ) (L m : ℕ) (hm : m ≤ N)
    (start : S.r v 0 ≤ b) (peak : b + 2 * (L : ℤ) ≤ S.r v m)
    (finish : S.r v N ≤ b) :
    L * L ≤ (S.band b L).card

axiom confinement {α : Type} {N : ℕ} (W : Wiring α N) (v : α) (b : ℤ) (L : ℕ) (start : W.r v 0 ≤ b)
    (finish : W.r v N ≤ b) (few : ((range N).filter fun t => b < W.r (W.dn t) t ∧ W.r (W.dn t) t ≤ b + L).card < L*L) :
    ∀ m ≤ N, W.r v m < b + 2 * (L : ℤ)

axiom direct {n : ℕ} (D : Strip n) (i : Fin n) (b : ℤ) (L m : ℕ) (hm : m ≤ D.len i)
    (start : D.r i 0 ≤ b) (peak : b + 2 * (L : ℤ) ≤ D.r i m)
    (finish : D.r i (D.len i) ≤ b) :
    L * L ≤ (D.events b L).card

axiom no_reverse {n : ℕ} (D : Strip n) {b : ℤ} {L : ℕ} {u v : Fin n} (h : (u,v) ∈ D.events b L) :
    (v,u) ∉ D.events b L

end Lax331100.Excursions
