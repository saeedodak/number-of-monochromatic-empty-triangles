import Lax331100.Contacts
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
---
title: Finite geometric and counting data from the triangle audit
type: definition
---
A mixed base determines a coordinate frame. The protection condition is tested
on pairs of tips. The remaining structures describe crossing lists and local
counts for an alternative reduction. Its extraction and processing hypotheses
are unnecessary for the direct proof of the quadratic lower bound.
-/

namespace Lax331100.Model
open Lax331100.Geometry Lax331100.Hull Lax331100.Contacts Finset
namespace Base
def P : Point := (0,0)
def Q : Point := (1,0)
noncomputable def U (a : Point) := -a.1 / a.2
noncomputable def V (a : Point) := (a.1 - 1) / a.2

variable (A : Finset Point)

def Tip (x : Point) : Prop :=
  x ∈ A ∧ 0 < x.2 ∧ ∀ z ∈ A, ¬ Inside P Q x z

def ProjGP : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, 0 < x.2 → 0 < y.2 → x ≠ y → U x ≠ U y ∧ V x ≠ V y

/-- If a pair of tips of the same colour contains the protected vertex, the
triangle on the matching base endpoint must have an interior point.
Allowing either endpoint only weakens this hypothesis. -/
def Protected (color : Point → Bool) (x : Point) : Prop :=
  ∀ i, Tip A i → ∀ j, Tip A j → (i = x ∨ j = x) → i ≠ j → color i = color j →
    ∃ p, (p = P ∨ p = Q) ∧ ∃ z ∈ A, Inside p i j z

end Base
namespace Recovery
def Y : Point := (0,0)
def X : Point := (1,0)
def Z : Point := (0,1)

structure Record (A : Finset Point) (d v : Point) : Prop where
  mem : v ∈ A
  outer : Inside d X Z Y
  second : Inside d X v Y
  third : Inside d Y Z v
  empty1 : ∀ w ∈ A, ¬Inside d Y v w
  empty2 : ∀ w ∈ A, ¬Inside Y v Z w

end Recovery
/-- Only the move and non-recrossing properties needed in the proof.
Ranks can be negated to treat a downward excursion. -/
structure Sweep (α : Type) (N : ℕ) where
  r : α → ℕ → ℤ
  down : ℕ → α
  step : ∀ x t, t < N → r x (t+1) ≤ r x t + 1 ∧ r x t ≤ r x (t+1) + 1
  uniqueDown : ∀ x t, t < N → r x (t+1) < r x t → down t = x
  passOver : ∀ x t, t < N → r x t < r x (t+1) →
    r (down t) t = r x t + 1 ∧
    ∀ s, t < s → s ≤ N → r (down t) s < r x s

namespace Sweep
variable {α : Type} {N : ℕ} (S : Sweep α N)

/-- The set of swaps descending from b+1 through b+L, inclusive. -/
def band (b : ℤ) (L : ℕ) : Finset ℕ :=
  (range N).filter fun t => b < S.r (S.down t) t ∧ S.r (S.down t) t ≤ b + L

end Sweep
structure Wiring (α : Type) (N : ℕ) where
  r : α → ℕ → ℤ
  up : ℕ → α
  dn : ℕ → α
  inj : ∀ t, t ≤ N → Function.Injective (fun x => r x t)
  adjacent : ∀ t, t < N → r (dn t) t = r (up t) t + 1
  ascent : ∀ t, t < N → r (up t) (t+1) = r (dn t) t
  descent : ∀ t, t < N → r (dn t) (t+1) = r (up t) t
  fixed : ∀ x t, t < N → x ≠ up t → x ≠ dn t → r x (t+1) = r x t
  once : ∀ t s, t < s → s < N → up t = dn s → dn t = up s → False

section
variable {n : ℕ}

/-- Decreasing lines and a common strictly increasing exit curve.
For each line, list the same-family swaps between the entrance and
exit curves. The rank just before the t-th swap is r i t. -/
structure Strip (n : ℕ) where
  slope : Fin n → ℝ
  intercept : Fin n → ℝ
  neg : ∀ i, slope i < 0
  curve : ℝ → ℝ
  mono : StrictMono curve
  stop : Fin n → ℝ
  meets : ∀ i, slope i * stop i + intercept i = curve (stop i)
  len : Fin n → ℕ
  z : Fin n → ℕ → ℝ
  order : ∀ i t s, t < s → s < len i → z i t < z i s
  before : ∀ i t, t < len i → z i t < stop i
  r : Fin n → ℕ → ℤ
  last : ∀ i, r i (len i) =
    ((univ.filter fun j => slope j * stop i + intercept j < curve (stop i)).card : ℤ)
  step : ∀ i t, t < len i → r i (t+1) ≤ r i t + 1 ∧ r i t ≤ r i (t+1) + 1
  other : Fin n → ℕ → Fin n
  equal : ∀ i t, t < len i → let j := other i t
    slope i * z i t + intercept i = slope j * z i t + intercept j
  rise : ∀ i t, t < len i → r i t < r i (t+1) →
    slope (other i t) < slope i ∧
    ∃ s, s < len (other i t) ∧ r (other i t) s = r i t + 1
  fall : ∀ i t, t < len i → r i (t+1) < r i t →
    slope i < slope (other i t)

namespace Strip
variable (D : Strip n)

/-- Each falling line gives its ordered pair with the rising line. -/
noncomputable def events (b : ℤ) (L : ℕ) : Finset (Fin n × Fin n) := by
  classical
  exact univ.filter (fun p => ∃ t, t < D.len p.1 ∧ D.other p.1 t = p.2 ∧
    D.r p.1 (t+1) < D.r p.1 t ∧ b < D.r p.1 t ∧ D.r p.1 t ≤ b + L)

end Strip
end
structure Selection (n : ℕ) where
  nodes : Finset ℕ
  k : ℕ → ℕ
  vertices : ℕ → Finset (Fin n)
  time : ℕ → Fin n → ℕ
  center : ℕ → Bool → ℤ
  rank : Fin n → Bool → ℕ → ℤ
  size : ∀ q ∈ nodes, k q ≤ 2*n
  earlier : ∀ q ∈ nodes, ∀ p ∈ nodes, q < p → k p ≤ k q
  step : ∀ u i t, rank u i (t+1) ≤ rank u i t + 2 ∧ rank u i t ≤ rank u i (t+1) + 2
  valid : ∀ q ∈ nodes, ∀ u ∈ vertices q, time q u < n
  inside : ∀ q ∈ nodes, ∀ u ∈ vertices q, ∀ i,
    center q i - 6 * (k q : ℤ) ≤ rank u i (time q u) ∧
    rank u i (time q u) ≤ center q i + 6 * (k q : ℤ)
  outside : ∀ q ∈ nodes, ∀ p ∈ nodes, q < p → ∀ u ∈ vertices q, u ∈ vertices p →
    ∃ i, rank u i (time p u) < center q i - 10 * (k q : ℤ) ∨
      center q i + 10 * (k q : ℤ) < rank u i (time p u)

namespace Selection
variable {n : ℕ} (S : Selection n)

def slots (q : ℕ) : Finset (Fin n × ℕ) :=
  (S.vertices q).biUnion fun u =>
    {u} ×ˢ Ico (S.time q u) (S.time q u + S.k q)

end Selection
section
variable {n : ℕ}

/-- The nonexceptional partners of one selected vertex u. -/
structure Mutual (S : Sample n) (u : Fin n) (T : Finset (Fin n)) where
  x : Fin n
  y : Fin n
  gp : orient (S.pt u) (S.pt x) (S.pt y) ≠ 0
  cut : ∀ v ∈ T, orient (S.pt u) (S.pt v) (S.pt x) *
    orient (S.pt u) (S.pt v) (S.pt y) < 0
  F : Fin n → Form
  H : Fin n → Form
  through : ∀ v ∈ T, (F v).atPt (S.pt u) = 0 ∧ (H v).atPt (S.pt v) = 0
  partner : ∀ v ∈ T, 0 < (F v).atPt (S.pt v)
  neighbors : ∀ v ∈ T, 0 < (H v).atPt (S.pt x) ∧ 0 < (H v).atPt (S.pt y)
  empty : ∀ v ∈ T, ∀ z, ¬ (0 < (F v).atPt (S.pt z) ∧ 0 < (H v).atPt (S.pt z))

end
abbrev Pair (n : ℕ) := Fin n × Fin n
variable {n A C G E : ℕ} {S : Sample n}

/-- The inverse density and all local constants can
be enlarged to a single integer A. The distinguished-event threshold
is 1/(C G). The fields are hypotheses, not postulates. -/
structure Ledger (S : Sample n) (A C G E : ℕ) where
  sel : Selection n
  g : ℕ → ℕ
  scale : ∀ q ∈ sel.nodes, C * G ≤ sel.k q
  groups : ∀ q ∈ sel.nodes, g q * sel.k q ≤ G * (sel.vertices q).card
  exceptional : ℕ → Finset (Pair n)
  boundary : ℕ → Finset (Pair n)
  fewEx : ∀ q ∈ sel.nodes, (exceptional q).card ≤ A * (sel.k q * g q)
  fewBd : ∀ q ∈ sel.nodes, C * G * (boundary q).card ≤ A * (sel.k q ^ 2 * g q)
  normal : ℕ → Fin n → Finset (Fin n)
  pool : ℕ → Fin n → Finset (Fin n)
  sub : ∀ q ∈ sel.nodes, ∀ u ∈ sel.vertices q, normal q u ⊆ pool q u
  witness : ∀ q ∈ sel.nodes, ∀ u ∈ sel.vertices q, Mutual S u (normal q u)
  inherited : ∀ q ∈ sel.nodes, ∀ u ∈ sel.vertices q, ∀ T ⊆ pool q u,
    Supported S T → G * T.card ≤ A * sel.k q
  leaves : Finset ℕ
  fewLeaves : G^2 * leaves.card ≤ 4 * n^2
  left : ℕ → Finset (Fin n)
  right : ℕ → Finset (Fin n)
  small : ∀ q ∈ leaves, (left q).card ≤ E ∧ (right q).card ≤ E
  canon : Pair n → Pair n
  meetings : Finset (Pair n)
  density : n^2 ≤ A * meetings.card
  cover : meetings ⊆ (sel.nodes.biUnion (fun q =>
      (exceptional q ∪ boundary q ∪
        ((sel.vertices q).biUnion fun u => {u} ×ˢ normal q u)).image canon)) ∪
      (leaves.biUnion fun q => left q ×ˢ right q)

abbrev Code (n : ℕ) := ℕ × Sample.Triple n

/-- All records for a fixed triple use one common normalized chart.
The first coordinate of each code is the cell, kept to simplify counting. -/
structure Coding (B : Finset (Pair n)) where
  cells : Finset ℕ
  labels : ℕ → Finset (Fin n)
  codes : Pair n → Finset (Code n)
  fit : ∀ b ∈ B, ∀ c ∈ codes b, c.1 ∈ cells ∧ c.2.1 ∈ labels c.1 ∧
    c.2.2.1 ∈ labels c.1 ∧ c.2.2.2 ∈ labels c.1
  chart : Code n → Fin n → Point
  one : ∀ c, Function.Injective (chart c)
  y : ∀ b ∈ B, ∀ c ∈ codes b, b.1 = c.2.2.1
  record : ∀ b ∈ B, ∀ c ∈ codes b, ∃ d,
    Recovery.Record (univ.image (chart c)) d (chart c b.2)
  gp : ∀ b ∈ B, ∀ b' ∈ B, ∀ c ∈ codes b, c ∈ codes b' → b.2 ≠ b'.2 →
    orient Recovery.Y (chart c b.2) (chart c b'.2) ≠ 0 ∧
    orient Recovery.Z (chart c b.2) (chart c b'.2) ≠ 0
  m : ℕ
  pos : 0 < m
  rich : ∀ b ∈ B, m ≤ (codes b).card

open Base
/-- Data of one repeated mixed base, in an affine frame.
The sign of the determinant of the frame is allowed to be negative. -/
structure Frame (S : Sample n) (d y v : Fin n) where
  pt : Fin n → Point
  color : Point → Bool
  factor : ℝ
  scale : ∀ i j k, orient (pt i) (pt j) (pt k) =
    factor * orient (S.pt i) (S.pt j) (S.pt k)
  origin : pt y = P
  unit : pt v = Q
  gp : ProjGP (univ.image pt)
  other : Fin n
  ne : pt d ≠ pt other
  first : Tip (univ.image pt) (pt d)
  second : Tip (univ.image pt) (pt other)
  clean : ∀ z ∈ univ.image pt, 0 < z.2 →
    min (U (pt d)) (U (pt other)) ≤ U z → U z ≤ max (U (pt d)) (U (pt other)) →
    min (V (pt d)) (V (pt other)) ≤ V z → V z ≤ max (V (pt d)) (V (pt other)) →
    Protected (univ.image pt) color z

/-- The sparse boundary count here is only for the mixed bases. -/
structure Network (S : Sample n) (R H : ℕ) where
  pairs : Finset (Pair n)
  bases : Finset (Pair n)
  dense : n^2 ≤ R * pairs.card
  split : ∀ p ∈ pairs, (S.pt p.1).1 < 0 ∧ 0 < (S.pt p.2).1
  x_unique : Function.Injective (fun i => (S.pt i).1)
  off_axis : ∀ i, (S.pt i).1 ≠ 0
  smallHull : ∀ T, Supported S T → H * T.card ≤ n

/-- Unverified input I. For a sufficiently small density of used sides,
construct a set in suitable coordinates and repeated mixed-base data.
The sample S' allows the generic perturbation and global half-turn. -/
def Extraction : Prop :=
  ∃ R : ℕ, 0 < R ∧ ∀ H : ℕ, 0 < H →
    ∃ M N : ℕ, 0 < M ∧ ∀ n ≥ N, ∀ S : Sample n, M * S.sides.card < n^2 →
      ∃ (S' : Sample n) (D : Network S' R H) (K : Coding D.bases),
        H * (∑ q ∈ K.cells, (K.labels q).card ^ 3) ≤ n^2 * K.m ∧
        ∀ p ∈ D.pairs, ∃ v, (p.2,v) ∈ D.bases ∧ Nonempty (Frame S' p.1 p.2 v)

/-- Unverified input II. A finite, uniform version of the geometric
processing argument. C precedes E and G, and H is chosen last. -/
def Processing : Prop :=
  ∀ R : ℕ, 0 < R → ∃ A : ℕ, 0 < A ∧ ∀ C : ℕ, 4 ≤ C →
    ∃ E : ℕ, ∀ G : ℕ, C ≤ G → ∃ H N : ℕ, 0 < H ∧
    ∀ n ≥ N, ∀ S : Sample n, ∀ D : Network S R H, H * D.bases.card ≤ n^2 →
      (∀ p ∈ D.pairs, ∃ v, (p.2,v) ∈ D.bases ∧ Contact S p.1 p.2 v) →
      Nonempty (Ledger S A C G E)

end Lax331100.Model
