import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
---
title: Empty monochromatic triangles and their distinct sides
type: definition
---
A sample consists of $n$ distinct points in the real plane with no three
collinear and a Boolean color on each point. A triangle is counted exactly
once by writing its labels in increasing order. The three strict orientation
tests for an interior point use the same sign. The emptiness test includes
both colors. The sides form a union of sets, so that a shared side counts once.
-/

namespace Lax331100.Geometry

open Finset
abbrev Point := ℝ × ℝ

def orient (p q r : Point) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

def Inside (p q r z : Point) : Prop :=
  (0 < orient p q z ∧ 0 < orient q r z ∧ 0 < orient r p z) ∨
  (orient p q z < 0 ∧ orient q r z < 0 ∧ orient r p z < 0)

structure Sample (n : ℕ) where
  pt : Fin n → Point
  color : Fin n → Bool
  distinct : Function.Injective pt
  gp : ∀ i j k, i ≠ j → j ≠ k → k ≠ i → orient (pt i) (pt j) (pt k) ≠ 0

namespace Sample
variable {n : ℕ} (S : Sample n)
abbrev Triple (n : ℕ) := Fin n × Fin n × Fin n

def Good (t : Triple n) : Prop :=
  let (i,j,k) := t
  i < j ∧ j < k ∧ S.color i = S.color j ∧ S.color j = S.color k ∧
  ∀ l, ¬ Inside (S.pt i) (S.pt j) (S.pt k) (S.pt l)

noncomputable def triangles : Finset (Triple n) := by
  classical
  exact univ.filter S.Good

def edges (t : Triple n) : Finset (Fin n × Fin n) :=
  let (i,j,k) := t
  {(i,j), (i,k), (j,k)}

noncomputable def sides : Finset (Fin n × Fin n) := S.triangles.biUnion edges

def ClosedUnderTriangles (U : Finset (Fin n)) : Prop :=
  ∀ {i j k l}, i ∈ U → j ∈ U → k ∈ U →
    Inside (S.pt i) (S.pt j) (S.pt k) (S.pt l) → l ∈ U

def part (U : Finset (Fin n)) (b : Bool) := U.filter fun i => S.color i = b

end Sample

/-- Uniform real lower bound for the number of counted triangles. -/
def Quadratic : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ S : Sample n,
    c * (n : ℝ)^2 ≤ (S.triangles.card : ℝ)

/-- An inverse integer formulation for the lower bound on distinct sides. -/
def ManySides : Prop :=
  ∃ M N : ℕ, 0 < M ∧ ∀ n ≥ N, ∀ S : Sample n, n^2 ≤ M * S.sides.card

end Lax331100.Geometry
