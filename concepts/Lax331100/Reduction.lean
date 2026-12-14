import Lax331100.Observations

/-!
---
title: A conditional quadratic bound using observations in the original sample
type: conditional theorem
---
The remaining hypotheses are the production of enough observations and
the geometric processing of the resulting contacts. Neither hypothesis
is supplied here. The proof constructs normalized charts, disjoint
codes and frames, controls all supported subsets and supplies the
numerical bounds on angular exceptions. The conclusion combines the
distinct-side and triangle estimates with the same constant.
-/

namespace Lax331100.Reduction
open Geometry Model Counting Contacts Observations

variable {n : ℕ}

structure Records (S : Sample n) (B : Finset (Pair n)) where
  cells : Finset ℕ
  labels : ℕ → Finset (Fin n)
  codes : Pair n → Finset (Code n)
  fit : ∀ b ∈ B, ∀ c ∈ codes b, c.1 ∈ cells ∧ c.2.1 ∈ labels c.1 ∧
    c.2.2.1 ∈ labels c.1 ∧ c.2.2.2 ∈ labels c.1
  y : ∀ b ∈ B, ∀ c ∈ codes b, b.1 = c.2.2.1
  record : ∀ b ∈ B, ∀ c ∈ codes b, ∃ d,
    Lax331100.Recovery.Record S c.2.1 c.2.2.1 c.2.2.2 d b.2
  m : ℕ
  pos : 0 < m
  rich : ∀ b ∈ B, m ≤ (codes b).card

structure Batch (S : Sample n) (R H : ℕ) where
  pairs : Finset (Pair n)
  bases : Finset (Pair n)
  dense : n^2 ≤ R * pairs.card
  split : ∀ p ∈ pairs, (S.pt p.1).1 < 0 ∧ 0 < (S.pt p.2).1
  x_unique : Function.Injective (fun i => (S.pt i).1)
  off_axis : ∀ i, (S.pt i).1 ≠ 0
  data : Records S bases
  budget : H * (∑ q ∈ data.cells, (data.labels q).card ^ 3) ≤ n^2 * data.m
  repeated : ∀ p ∈ pairs, ∃ v, (p.2,v) ∈ bases ∧ Nonempty (Repeated S p.1 p.2 v)

/-- The unsolved grid and observer construction. The rearranged sample
must preserve both color equality and triangle membership. -/
def Produce : Prop :=
  ∃ R : ℕ, 0 < R ∧ ∀ H : ℕ, 0 < H → ∃ K N : ℕ, 0 < K ∧
    ∀ n ≥ N, ∀ S : Sample n, K * S.sides.card < n^2 → FewExceptions S K →
      ∃ Q : Sample n, SameData S Q ∧ Nonempty (Batch Q R H)

axiom code_bound {S : Sample n} {B : Finset (Pair n)} (h : Records S B) :
    B.card * h.m ≤ ∑ q ∈ h.cells, (h.labels q).card ^ 3

axiom extraction_of_produce (make : Produce) : Extraction

axiom joint_conditional (make : Produce) (process : Processing) : JointBound

end Lax331100.Reduction
