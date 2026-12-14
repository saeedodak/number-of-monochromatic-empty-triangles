import Lax331100.Counting
import Lax331100Proofs.Hull
import Mathlib.Tactic.Positivity

namespace Lax331100Proofs
open Finset Lax331100.Geometry Lax331100.Hull Lax331100.Counting
variable {n : ℕ} (S : Sample n)

/--
---
conclusion: Lax331100.Counting.sides_le
---
The cardinality of a union is at most the sum of the cardinalities.
-/
theorem sides_le : S.sides.card ≤ 3 * S.triangles.card := by
  classical
  apply card_biUnion_le.trans
  rw [mul_comm]
  have count (t : Sample.Triple n) (ht : t ∈ S.triangles) : (Sample.edges t).card = 3 := by
    rcases t with ⟨i,j,k⟩
    obtain ⟨ij,jk,_⟩ := (mem_filter.mp ht).2
    simp [Sample.edges,ij.ne,jk.ne]
  exact (sum_const_nat count).le

/--
---
conclusion: Lax331100.Counting.large_hull
---
If $n$ is at least $8H$, subtracting four vertices retains at least
half the guaranteed number. Apply the squared hull inequality.
-/
theorem large_hull (T : Finset (Fin n)) (ht : Supported S T)
    (H : ℕ) (hn : 8 * H ≤ n) (h : n ≤ H * T.card) :
    n^2 ≤ 32 * H^2 * S.sides.card ∧ n^2 ≤ 96 * H^2 * S.triangles.card := by
  have aux := Nat.mul_le_mul_left H (show T.card ≤ T.card - 4 + 4 by omega)
  rw [mul_add] at aux
  have le : n ≤ (2 * H) * (T.card - 4) := by rw [mul_assoc]; omega
  have main : n^2 ≤ 32 * H^2 * S.sides.card := by
    calc
      _ ≤ ((2 * H) * (T.card - 4))^2 := Nat.pow_le_pow_left le 2
      _ = (2 * H)^2 * (T.card - 4)^2 := mul_pow _ _ _
      _ ≤ (2 * H)^2 * (8 * S.sides.card) := Nat.mul_le_mul_left _ (hull_bound S T ht)
      _ = _ := by ring
  exact ⟨main,main.trans ((Nat.mul_le_mul_left _ (sides_le S)).trans_eq (by ring))⟩

/--
---
conclusion: Lax331100.Counting.sides_to_joint
---
Choose $c=1/M$ in the statement of the paper. Each counted triangle
contributes at most three distinct sides.
-/
theorem sides_to_joint (h : ManySides) : JointBound := by
  obtain ⟨M,N,hM,uniform⟩ := h
  refine ⟨1 / (M : ℝ),by positivity,N,?_⟩
  intro m hm Q
  have r : (m : ℝ)^2 ≤ M * (Q.sides.card : ℝ) := by exact_mod_cast uniform m hm Q
  have e : (1 / (M : ℝ)) * (m : ℝ)^2 ≤ Q.sides.card := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm]
    exact r
  have d : (Q.sides.card : ℝ) ≤ 3 * (Q.triangles.card : ℝ) := by exact_mod_cast sides_le Q
  refine ⟨e,?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ (3 : ℝ)]
  exact e.trans d

end Lax331100Proofs
