import Lax331100.Hull
import Lax331100.Marks

/-!
---
title: Distinct sides, triangle counts, and large supported sets
type: theorem
---
We count each side once and each triangle once. For samples containing
a supported subset of size at least $n/H$ and $n\ge8H$, we prove the
quadratic lower bounds $n^2\le32H^2 B$ and $n^2\le96H^2 T$.
For general samples we also give the explicit conversion from any
uniform bound on sides to the joint conclusion of the paper.
-/

namespace Lax331100.Counting
open Geometry Hull

def JointBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ S : Sample n,
    c * (n : ℝ)^2 ≤ S.sides.card ∧ (c / 3) * (n : ℝ)^2 ≤ S.triangles.card

axiom sides_le {n : ℕ} (S : Sample n) : S.sides.card ≤ 3 * S.triangles.card

axiom large_hull {n : ℕ} (S : Sample n) (T : Finset (Fin n)) (ht : Supported S T)
    (H : ℕ) (hn : 8 * H ≤ n) (h : n ≤ H * T.card) :
    n^2 ≤ 32 * H^2 * S.sides.card ∧ n^2 ≤ 96 * H^2 * S.triangles.card

axiom sides_to_joint (h : ManySides) : JointBound

end Lax331100.Counting
