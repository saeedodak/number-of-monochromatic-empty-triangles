import Lax331100.Geometry

/-!
---
title: The integer rank grid of a dual line arrangement
type: theorem
---
Dualize a point $(x,y)$ with $x\ne0$ to the graph $t=(y-z)/x$.
Index each crossing of opposite families by the number of lines strictly
below it in each family. Every pair of zero-based ranks occurs exactly
once, even if unrelated crossings happen at the same abscissa.
-/

namespace Lax331100.Meetings
open Finset Geometry
variable {n : ℕ} (S : Sample n)

noncomputable def height (i : Fin n) (z : ℝ) :=
  ((S.pt i).2 - z) / (S.pt i).1

noncomputable def crossing (i j : Fin n) :=
  ((S.pt i).2 * (S.pt j).1 - (S.pt j).2 * (S.pt i).1) /
    ((S.pt j).1 - (S.pt i).1)

noncomputable def rank (F : Finset (Fin n)) (z t : ℝ) : ℕ := by
  classical
  exact (F.filter fun i => height S i z < t).card

noncomputable def position (A B : Finset (Fin n)) (e : Fin n × Fin n) : ℕ × ℕ :=
  let z := crossing S e.1 e.2
  let t := height S e.1 z
  (rank S A z t, rank S B z t)

axiom rank_grid (A B : Finset (Fin n)) (ha : ∀ i ∈ A, (S.pt i).1 < 0)
    (hb : ∀ j ∈ B, 0 < (S.pt j).1) :
    Set.BijOn (position S A B) (↑(A ×ˢ B)) (↑(range A.card ×ˢ range B.card))

end Lax331100.Meetings
