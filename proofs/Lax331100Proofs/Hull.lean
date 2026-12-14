import Lax331100.Hull
import Lax331100Proofs.Fan
import Mathlib.Tactic.LinearCombination

namespace Lax331100Proofs
open Finset Lax331100.Geometry Lax331100.Hull

-- Three points on the zero set of a nonconstant affine form are collinear.
theorem line_zero (F : Form) (p q r : Point)
    (a : F.atPt p = 0) (b : F.atPt q = 0) (c : F.atPt r = 0) :
    orient p q r = 0 := by
  unfold Form.atPt at a b c
  unfold orient
  rcases F.regular with h | h
  · apply (mul_eq_zero.mp (show F.a * _ = 0 from ?_)).resolve_left h
    linear_combination (r.2-p.2)*(b-a) - (q.2-p.2)*(c-a)
  · apply (mul_eq_zero.mp (show F.b * _ = 0 from ?_)).resolve_left h
    linear_combination (q.1-p.1)*(c-a) - (r.1-p.1)*(b-a)

theorem weighted_neg {a b c u v w : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) (hc : c ≤ 0)
    (ne : ¬(a = 0 ∧ b = 0 ∧ c = 0)) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    u*a + v*b + w*c < 0 := by
  have x := mul_nonpos_of_nonneg_of_nonpos hu.le ha
  have y := mul_nonpos_of_nonneg_of_nonpos hv.le hb
  have z := mul_nonpos_of_nonneg_of_nonpos hw.le hc
  by_contra! h
  exact ne ⟨(mul_eq_zero.mp (show u*a = 0 by linarith)).resolve_left hu.ne',
    (mul_eq_zero.mp (show v*b = 0 by linarith)).resolve_left hv.ne',
    (mul_eq_zero.mp (show w*c = 0 by linarith)).resolve_left hw.ne'⟩

theorem interior_strict (F : Form) {p q r z : Point} (h : Inside p q r z)
    (a : F.atPt p ≤ 0) (b : F.atPt q ≤ 0) (c : F.atPt r ≤ 0) :
    F.atPt z < 0 := by
  have total : orient p q r = orient q r z + orient r p z + orient p q z := by
    unfold orient
    ring
  have nd : orient p q r ≠ 0 := by
    rcases h with ⟨x,y,t⟩ | ⟨x,y,t⟩ <;> linarith
  have ne : ¬(F.atPt p = 0 ∧ F.atPt q = 0 ∧ F.atPt r = 0) :=
    fun e => nd (line_zero F p q r e.1 e.2.1 e.2.2)
  have aff : orient p q r * F.atPt z =
      orient q r z * F.atPt p + orient r p z * F.atPt q + orient p q z * F.atPt r := by
    unfold orient Form.atPt
    ring
  rcases h with ⟨x,y,t⟩ | ⟨x,y,t⟩
  · have u := weighted_neg a b c ne y t x
    rw [← aff] at u
    exact neg_of_mul_neg_right u (by linarith)
  · have u := weighted_neg a b c ne (neg_pos.mpr y) (neg_pos.mpr t) (neg_pos.mpr x)
    have v : (-orient p q r) * F.atPt z < 0 := by linarith
    exact neg_of_mul_neg_right v (by linarith)

variable {n : ℕ} (S : Sample n) (T : Finset (Fin n))

noncomputable def core : Finset (Fin n) := by
  classical
  exact univ.filter fun i => ∀ F : Form, (∀ j ∈ T, F.atPt (S.pt j) ≤ 0) →
    F.atPt (S.pt i) < 0

noncomputable def region (b : Bool) := core S T ∪ S.part T b

theorem region_closed (b : Bool) : S.ClosedUnderTriangles (region S T b) := by
  classical
  intro i j k l hi hj hk hz
  apply mem_union_left
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  intro F hF
  have weak (v) (hv : v ∈ region S T b) : F.atPt (S.pt v) ≤ 0 := by
    rcases mem_union.mp hv with u | u
    · exact ((mem_filter.mp u).2 F hF).le
    · exact hF v (mem_filter.mp u).1
  exact interior_strict F hz (weak i hi) (weak j hj) (weak k hk)

theorem region_color (ht : Supported S T) (b : Bool) :
    (S.part (region S T b) b).card = (S.part (core S T) b).card + (S.part T b).card := by
  classical
  have dis : Disjoint (S.part (core S T) b) (S.part T b) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨F,eq,hF⟩ := ht i (mem_filter.mp hj).1
    exact (ne_of_lt ((mem_filter.mp (mem_filter.mp hi).1).2 F hF)) eq
  rw [← card_union_of_disjoint dis]
  congr 1
  ext i
  simp only [region, Sample.part, mem_filter, mem_union]
  tauto

theorem region_other (b : Bool) :
    S.part (region S T b) (!b) = S.part (core S T) (!b) := by
  ext i
  cases b <;> cases h : S.color i <;> simp [region,Sample.part,h]

theorem imbalance_sq (m l B : ℕ) (h : m^2 ≤ 2*B + m*(l+2)) :
    (m - (l+2))^2 ≤ 2*B := by
  by_cases a : l + 2 ≤ m
  · have t : m - (l + 2) + (l + 2) = m := Nat.sub_add_cancel a
    have e := congrArg (fun x => m*x) t
    change m * (m - (l+2) + (l+2)) = m*m at e
    rw [mul_add] at e
    rw [sq] at h ⊢
    exact (Nat.mul_le_mul_right _ (Nat.sub_le m (l+2))).trans (by omega)
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    simp

theorem two_counts (a b r s B : ℕ)
    (hr : (a + r - (b + 2))^2 ≤ 2 * B) (hs : (b + s - (a + 2))^2 ≤ 2 * B) :
    (r + s - 4)^2 ≤ 8 * B := by
  let x := a + r - (b + 2)
  let y := b + s - (a + 2)
  have h : r+s-4 ≤ x+y := by omega
  calc
    _ ≤ (x+y)^2 := Nat.pow_le_pow_left h 2
    _ ≤ 2 * x^2 + 2 * y^2 := by nlinarith [sq_nonneg ((x : ℤ) - y)]
    _ ≤ _ := by unfold x y; omega

/--
---
conclusion: Lax331100.Hull.hull_bound
---
Retain only red supported vertices in one region and only blue
supported vertices in the other. The signed differences cancel on
their common interior. This gives the full constant even for ties.
-/
theorem hull_bound (ht : Supported S T) : (T.card - 4)^2 ≤ 8 * S.sides.card := by
  have h (b : Bool) := discrepancy S (region S T b) b (region_closed S T b)
  have d (b : Bool) :
      ((S.part (core S T) b).card + (S.part T b).card -
       ((S.part (core S T) (!b)).card + 2))^2 ≤ 2 * S.sides.card := by
    have e := h b
    rw [region_color S T ht b, region_other S T b] at e
    exact imbalance_sq _ _ _ e
  have cols : (S.part T true).card + (S.part T false).card = T.card := by
    simpa [Sample.part] using (card_filter_add_card_filter_not (s := T)
      (fun i => S.color i = true))
  rw [← cols]
  exact two_counts _ _ _ _ _ (d true) (d false)

end Lax331100Proofs
