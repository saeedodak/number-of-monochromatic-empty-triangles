import Lax331100Proofs.Crossing

namespace Lax331100Proofs.Direct
open Finset Lax331100.Geometry Lax331100.Hull Lax331100.Contacts
variable {n : ℕ} {S : Sample n} {a : Axes S} {d : Split a}
variable {P : Finset (Fin n)} {u v w x y : Fin n} {k : ℕ}

noncomputable def ends (a : Axes S) (P : Finset (Fin n)) (v : Fin n) : Finset (Fin n) := by
  classical
  exact (P.filter fun i => ∀ j ∈ P, a.idx v i ≤ a.idx v j) ∪
    (P.filter fun i => ∀ j ∈ P, a.idx v j ≤ a.idx v i)

noncomputable def outer (a : Axes S) (P : Finset (Fin n)) (k : ℕ) (e : Stamp n) :=
  ends a P e.1 ∪ exits S P (fun i => a.idx e.1 i / k ≤ e.2) ∪
    exits S P (fun i => e.2 ≤ a.idx e.1 i / k)

noncomputable def inner (a : Axes S) (P : Finset (Fin n)) (e : Edge n) :=
  exits S P (fun i => a.idx e.1 i < a.idx e.1 e.2) ∪
    exits S P (fun i => a.idx e.1 e.2 < a.idx e.1 i)

theorem outer_count (h : Apart a v P) (k b : ℕ) :
    (outer a P k (v,b)).card ≤ 6 := by
  classical
  have sm : (ends a P v).card ≤ 2 := by
    unfold ends
    apply (card_union_le _ _).trans
    apply Nat.add_le_add (show _ ≤ 1 from ?_) (show _ ≤ 1 from ?_)
    all_goals
      apply card_le_one.mpr
      intro i hi j hj
      obtain ⟨mi,pi⟩ := mem_filter.mp hi
      obtain ⟨mj,pj⟩ := mem_filter.mp hj
      apply a.idx_injective (h.ne mi) (h.ne mj)
      have := pi j mj
      have := pj i mi
      omega
  have l := exit_count h (fun i => a.idx v i / k ≤ b) (.inl (by
    intro i _ j _ p q
    exact lt_of_not_ge fun g => q ((Nat.div_le_div_right g).trans p)))
  have r := exit_count h (fun i => b ≤ a.idx v i / k) (.inr (by
    intro i _ j _ p q
    exact lt_of_not_ge fun g => q (p.trans (Nat.div_le_div_right g))))
  exact (card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add sm l)) r)

theorem inner_count (h : Apart a v P) (w : Fin n) :
    (inner a P (v,w)).card ≤ 4 := by
  have l := exit_count h (fun i => a.idx v i < a.idx v w)
    (.inl (by intro i _ j _ p q; omega))
  have r := exit_count h (fun i => a.idx v w < a.idx v i)
    (.inr (by intro i _ j _ p q; omega))
  exact (card_union_le _ _).trans (Nat.add_le_add l r)

theorem split_at (h : Apart a v P) (hu : u ∈ P) (c : Corner S P u x y)
    (miss : u ∉ outer a P k (v,a.idx v u / k)) : D S u v x * D S u v y < 0 := by
  classical
  by_contra! e
  apply miss
  apply mem_union_left
  apply mem_union_left
  apply mem_union.mpr
  rcases c.tangent e with g | g
  · right
    refine mem_filter.mpr ⟨hu,?_⟩
    intro i hi
    apply le_of_not_gt
    intro lt
    have pos := (h.cmp hu hi).mp lt
    rw [show D S v u i = -D S u v i from flip _ _ _] at pos
    linarith [g i hi]
  · left
    refine mem_filter.mpr ⟨hu,?_⟩
    intro i hi
    apply le_of_not_gt
    intro lt
    have pos := (h.cmp hi hu).mp lt
    rw [show D S v i u = D S u v i from (cyc _ _ _).symm] at pos
    linarith [g i hi]

theorem cut_between (h : Apart a v P) (hu : u ∈ P) (hx : x ∈ P)
    {r : ℝ} (pos : side S v w u r) (neg : ¬side S v w x r) :
    (a.idx v u < a.idx v w ∧ a.idx v w ≤ a.idx v x) ∨
    (a.idx v w < a.idx v u ∧ a.idx v x ≤ a.idx v w) := by
  change 0 < r * D S v w u at pos
  change ¬0 < r * D S v w x at neg
  have vw : v ≠ w := by rintro rfl; simp [D,orient] at pos
  have fac : 0 < (a.x u - a.x v)*(a.x x - a.x v) := by
    rcases h with g | g
    · exact mul_pos (sub_pos.mpr (g _ hu)) (sub_pos.mpr (g _ hx))
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (g _ hu)) (sub_neg.mpr (g _ hx))
  rw [a.det_slope] at pos neg
  have b : (a.m v u - a.m v w) * (a.m v x - a.m v w) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ fac
    apply nonpos_of_mul_nonpos_right _ (sq_pos_of_ne_zero
      (show r*(a.x w - a.x v) ≠ 0 from mul_ne_zero
        (left_ne_zero_of_mul pos.ne') (sub_ne_zero.mpr (a.inj.ne vw.symm))))
    convert mul_nonpos_of_nonneg_of_nonpos pos.le (le_of_not_gt neg) using 1
    ring
  have ne : a.m v u ≠ a.m v w := by intro e; simp [e] at pos
  rcases ne.lt_or_gt with t | t
  · left
    refine ⟨(a.idx_order (h.ne hu) vw).mpr t,le_of_not_gt (fun e => ?_)⟩
    exact b.not_gt (mul_pos_of_neg_of_neg (sub_neg.mpr t)
      (sub_neg.mpr ((a.idx_order (h.ne hx) vw).mp e)))
  · right
    refine ⟨(a.idx_order vw (h.ne hu)).mpr t,le_of_not_gt (fun e => ?_)⟩
    exact b.not_gt (mul_pos (sub_pos.mpr t)
      (sub_pos.mpr ((a.idx_order vw (h.ne hx)).mp e)))

end Lax331100Proofs.Direct
