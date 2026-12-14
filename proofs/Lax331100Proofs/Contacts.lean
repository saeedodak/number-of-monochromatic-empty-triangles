import Lax331100.Contacts
import Lax331100Proofs.Counting
import Lax331100Proofs.Marks

namespace Lax331100Proofs
open Finset Lax331100.Geometry Lax331100.Counting Lax331100.Hull
open Lax331100.Marks Lax331100.Contacts

variable {n : ℕ}

theorem sides_unchanged {S Q : Sample n} (h : SameData S Q) : S.sides = Q.sides := by
  classical
  have t : S.triangles = Q.triangles := by
    ext ⟨i,j,k⟩
    simp only [Sample.triangles,mem_filter,Sample.Good,h.1,h.2]
  unfold Sample.sides
  rw [t]

theorem few {S : Sample n} {K : ℕ} (hn : 24 * K ≤ n)
    (hs : 24*K*S.sides.card ≤ n^2) : FewExceptions S K := by
  intro U hU
  have a : U.card ≤ n := by simpa using card_le_univ U
  have un : 24*K*U.card ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul hn a
  have h := Nat.mul_le_mul_left K (angular_exceptions S U hU)
  apply h.trans
  rw [← mul_assoc,mul_add]
  rw [show 24*K = 2*(K*12) by ring,mul_assoc] at hs un
  omega

theorem side_reduction (construct : Construction) (pack : Packing) : ManySides := by
  obtain ⟨R,r,make⟩ := construct
  obtain ⟨H,N,h,exclude⟩ := pack R r
  obtain ⟨K,L,k,get⟩ := make H h
  let M := 24*K + 32*H^2
  refine ⟨M, N+L+24*K+8*H, by unfold M; omega, ?_⟩
  intro m hm S
  by_contra! contra
  have h1 : 24*K*S.sides.card < m^2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 24*K ≤ M by unfold M; omega)) contra
  have h2 : K*S.sides.card < m^2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : K ≤ 24*K)) h1
  obtain ⟨Q,D,same,dense,bases⟩ := get m (by omega) S h2 (few (by omega) h1.le)
  have size (T) (ht : Supported Q T) : H*T.card ≤ m := by
    by_contra! big
    have low := (large_hull Q T ht H (by omega) big.le).1
    rw [← sides_unchanged same] at low
    exact contra.not_ge (low.trans (Nat.mul_le_mul_right _ (by unfold M; omega)))
  exact dense.not_gt (exclude m (by omega) Q D bases size)

/--
---
conclusion: Lax331100.Contacts.reduction
---
Apply the two hypotheses at compatible thresholds. The fan and hull
bounds supply the required exceptional-pair and supported-set bounds.
Neither geometric hypothesis is declared as an axiom in this proof.
-/
theorem reduction (construct : Construction) (pack : Packing) : JointBound :=
  sides_to_joint (side_reduction construct pack)

end Lax331100Proofs
