import Lax331100.Counting

/-!
---
title: Reduction of the general lower bound to two contact-pair propositions
type: conditional theorem
---
This module records an alternative reduction from the original audit.
The direct proof establishes Construction and uses contacts in both
directions for its packing argument.
Construction requires a positive density of contacts with few distinct
bases when few sides are used. Packing excludes that density when both
the base count and the largest supported subset are small. The output
of this module is the implication from these propositions to the general
lower bound. It includes all choices of thresholds.
-/

namespace Lax331100.Contacts
open Finset Geometry Hull Marks Counting

variable {n : ℕ}

def side (S : Sample n) (i j k : Fin n) (s : ℝ) :=
  0 < s * orient (S.pt i) (S.pt j) (S.pt k)

def Contact (S : Sample n) (d y v : Fin n) : Prop :=
  ∃ (f : Fin n) (s t : ℝ), side S y v d s ∧ side S y v f s ∧
    side S d f y t ∧ side S d f v t ∧
    ∀ i, side S y v i s → ¬ side S d f i t

/-- A base is recorded as an ordered pair. Repetitions of that pair count once. -/
structure Family (S : Sample n) where
  pairs : Finset (Fin n × Fin n)
  bases : Finset (Fin n × Fin n)
  split : ∀ p ∈ pairs, (S.pt p.1).1 < 0 ∧ 0 < (S.pt p.2).1
  offAxis : ∀ i, (S.pt i).1 ≠ 0
  distinctX : Function.Injective (fun i => (S.pt i).1)
  witness : ∀ p ∈ pairs, ∃ v, (p.2,v) ∈ bases ∧ Contact S p.1 p.2 v

/-- Reorientation, color interchange or perturbation may be used if
the color classes and strict triangle memberships are preserved. -/
def SameData (S Q : Sample n) : Prop :=
  (∀ i j, S.color i = S.color j ↔ Q.color i = Q.color j) ∧
  (∀ i j k l, Inside (S.pt i) (S.pt j) (S.pt k) (S.pt l) ↔
    Inside (Q.pt i) (Q.pt j) (Q.pt k) (Q.pt l))

def FewExceptions (S : Sample n) (K : ℕ) : Prop :=
  ∀ U, S.ClosedUnderTriangles U → K * (∑ p ∈ U, (exceptions S U p).card) ≤ n^2

/-- A dense family of directed contacts using a small set of bases. -/
def Construction : Prop :=
  ∃ R : ℕ, 0 < R ∧ ∀ H : ℕ, 0 < H → ∃ K N : ℕ, 0 < K ∧
    ∀ n ≥ N, ∀ S : Sample n, K * S.sides.card < n^2 → FewExceptions S K →
      ∃ (Q : Sample n) (D : Family Q), SameData S Q ∧
        n^2 ≤ R * D.pairs.card ∧ H * D.bases.card ≤ n^2

/-- The one-directional packing hypothesis in the alternative reduction. -/
def Packing : Prop :=
  ∀ R : ℕ, 0 < R → ∃ H N : ℕ, 0 < H ∧ ∀ n ≥ N, ∀ S : Sample n, ∀ D : Family S,
    H * D.bases.card ≤ n^2 → (∀ T, Supported S T → H * T.card ≤ n) →
    R * D.pairs.card < n^2

axiom reduction (construct : Construction) (pack : Packing) : JointBound

end Lax331100.Contacts
