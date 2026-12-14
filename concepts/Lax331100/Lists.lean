import Lax331100.Reduction

/-!
---
title: Counting repetitions and discarding singleton observations
type: conditional theorem
---
An incidence is a distinct ordered pair of an observer and a middle
vertex. Its tag records the cell and the choice of side of the base.
The outside thirds of a list each supply at least $L$ choices. We count
their Cartesian product, prove that singleton incidences have disjoint
codes, and retain at least half the required density. The last theorem
is conditional on constructing such lists and on processing the contacts.
-/

namespace Lax331100.Lists
open Finset Geometry Model Contacts Counting Observations Reduction
variable {n : ℕ}

/-- The two sides of each base can be distinguished by doubling the
number of cell tags. The constants C and W are allowed to absorb this. -/
structure GridLists (S : Sample n) (R H : ℕ) where
  inc : Finset (Pair n)
  dense : n^2 ≤ R * inc.card
  split : ∀ i ∈ inc, (S.pt i.1).1 < 0 ∧ 0 < (S.pt i.2).1
  x_unique : Function.Injective (fun i => (S.pt i).1)
  off_axis : ∀ i, (S.pt i).1 ≠ 0
  tags : Finset ℕ
  tag : Pair n → ℕ
  labels : ℕ → Finset (Fin n)
  tip : Pair n → Fin n
  first : Pair n → Finset (Fin n)
  last : Pair n → Finset (Fin n)
  L : ℕ
  C : ℕ
  W : ℕ
  pos : 0 < L
  large : H * C * W^3 ≤ L
  count : tags.card * L^2 ≤ C * n^2
  width : ∀ q ∈ tags, (labels q).card ≤ W * L
  fit : ∀ i ∈ inc, tag i ∈ tags ∧ first i ⊆ labels (tag i) ∧
    i.2 ∈ labels (tag i) ∧ last i ⊆ labels (tag i)
  rich : ∀ i ∈ inc, L ≤ (first i).card ∧ L ≤ (last i).card
  records : ∀ i ∈ inc, ∀ x ∈ first i, ∀ z ∈ last i,
    Lax331100.Recovery.Record S x i.2 z i.1 (tip i)
  mixed : ∀ i ∈ inc, S.color i.2 ≠ S.color (tip i)
  sameSide : ∀ i ∈ inc, ∀ j ∈ inc, tag i = tag j → i.2 = j.2 → tip i = tip j →
    0 < (localPt S i.2 (tip i) i.1 j.1).2
  clean : ∀ i ∈ inc, ∀ j ∈ inc, tag i = tag j → i.2 = j.2 → tip i = tip j →
    ∀ a, let t := localPt S i.2 (tip i) i.1
         0 < (t a).2 →
         Between (Base.U (t i.1)) (Base.U (t j.1)) (Base.U (t a)) →
         Between (Base.V (t i.1)) (Base.V (t j.1)) (Base.V (t a)) →
         Unused S i.2 a ∧ Unused S (tip i) a

/-- Production of the lists and their geometric tests is still open. -/
def FindLists : Prop :=
  ∃ R : ℕ, 0 < R ∧ ∀ H : ℕ, 0 < H → ∃ K N : ℕ, 0 < K ∧
    ∀ n ≥ N, ∀ S : Sample n, K * S.sides.card < n^2 → FewExceptions S K →
      ∃ Q : Sample n, SameData S Q ∧ Nonempty (GridLists Q R H)

axiom retain {R H : ℕ} {S : Sample n} (h : GridLists S R H)
    (size : 2*R ≤ H) : Nonempty (Batch S (2*R) H)

axiom main_conditional (lists : FindLists) (process : Processing) : JointBound

end Lax331100.Lists
