import Lax331100.Marks
import Lax331100Proofs.Fan
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Lax331100Proofs
open Finset Lax331100.Geometry Lax331100.Marks
variable {n : ℕ} (S : Sample n) (U : Finset (Fin n)) (p : Fin n)

noncomputable def starts := by
  classical
  exact U.filter fun x => ∃ z r, Slot S U p x z r
noncomputable def ends := by
  classical
  exact U.filter fun r => ∃ x z, Slot S U p x z r
noncomputable def middles := by
  classical
  exact U.filter fun z => ∃ x r, Slot S U p x z r

theorem slot_clear {x z r : Fin n} (h : Slot S U p x z r) :
    Clear S (S.part U (S.color p)) p x r := by
  obtain ⟨_,hr,hz,pos,_,one⟩ := h
  refine ⟨hr,pos,?_⟩
  intro w hw xw wr
  obtain ⟨wu,wc⟩ := mem_filter.mp hw
  have eq := one w wu xw wr
  subst w
  have c := (mem_filter.mp hz).2
  rw [wc] at c
  revert c; cases S.color p <;> simp

theorem slot_ne {x z r : Fin n} (h : Slot S U p x z r) : p ≠ x := by
  intro e
  have t := h.2.2.2.1
  rw [← e] at t
  simp [orient] at t

theorem unique_end {x z y w r : Fin n}
    (h : Slot S U p x z r) (g : Slot S U p y w r) : x = y := by
  by_contra xy
  rcases turn S (slot_ne S U p h) (slot_ne S U p g) xy with a | a
  · exact (slot_clear S U p h).2.2 y g.1 a g.2.2.2.1
  · exact (slot_clear S U p g).2.2 x h.1 a h.2.2.2.1

theorem unique_middle {x z y r t : Fin n}
    (h : Slot S U p x z r) (g : Slot S U p y z t) : x = y := by
  exact one_blocker S h.1 g.1 (slot_ne S U p h) (slot_ne S U p g)
    (z := z) ⟨r,slot_clear S U p h,sector_signs S h.2.2.2.1 h.2.2.2.2.1⟩
    ⟨t,slot_clear S U p g,sector_signs S g.2.2.2.1 g.2.2.2.2.1⟩

theorem relation_count {A B : Finset (Fin n)} (R : Fin n → Fin n → Prop)
    (existsB : ∀ a ∈ A, ∃ b ∈ B, R a b)
    (one : ∀ a a' b, R a b → R a' b → a = a') : A.card ≤ B.card := by
  have e (a : ↥A) : ∃ b : ↥B, R a b := by
    obtain ⟨b,hb,h⟩ := existsB a a.property
    exact ⟨⟨b,hb⟩,h⟩
  let f := fun a => Classical.choose (e a)
  have spec (a : ↥A) : R a (f a) := Classical.choose_spec (e a)
  apply card_le_card_of_injective (f := f)
  intro x y he
  have h := spec x
  rw [he] at h
  exact Subtype.ext (one _ _ _ h (spec y))

theorem regular_count :
    (exceptions S U p).card + 3 * (starts S U p).card ≤
      U.card + (S.part U (S.color p)).card := by
  classical
  let X := starts S U p
  let Y := ends S U p
  let Z := middles S U p
  have ye : X.card ≤ Y.card := by
    apply relation_count (fun x r => ∃ z, Slot S U p x z r)
    · intro x hx
      obtain ⟨z,r,h⟩ := (mem_filter.mp hx).2
      exact ⟨r,mem_filter.mpr ⟨(mem_filter.mp h.2.1).1,x,z,h⟩,z,h⟩
    · rintro x y r ⟨_,h⟩ ⟨_,g⟩
      exact unique_end S U p h g
  have ze : X.card ≤ Z.card := by
    apply relation_count (fun x z => ∃ r, Slot S U p x z r)
    · intro x hx
      obtain ⟨z,r,h⟩ := (mem_filter.mp hx).2
      exact ⟨z,mem_filter.mpr ⟨(mem_filter.mp h.2.2.1).1,x,r,h⟩,r,h⟩
    · rintro x y z ⟨_,h⟩ ⟨_,g⟩
      exact unique_middle S U p h g
  have xu : X ∪ Y ⊆ S.part U (S.color p) := by
    intro x hx
    rcases mem_union.mp hx with j | j
    · obtain ⟨_,_,h⟩ := (mem_filter.mp j).2
      exact h.1
    · obtain ⟨_,_,h⟩ := (mem_filter.mp j).2
      exact h.2.1
  have dis : Disjoint Z (X ∩ Y) := by
    apply disjoint_left.mpr
    intro z hz h
    obtain ⟨_,_,g⟩ := (mem_filter.mp hz).2
    have a := (mem_filter.mp g.2.2.1).2
    have b := (mem_filter.mp (xu (mem_union_left _ (mem_inter.mp h).1))).2
    rw [b] at a
    revert a; cases S.color p <;> simp
  have reg : U.filter (Regular S U p) = Z ∪ (X ∩ Y) := by
    ext x
    simp only [X,Y,Z,starts,ends,middles,mem_filter,mem_union,mem_inter,Regular]
    by_cases hx : x ∈ U <;> simp [hx]
  have cnt : (U.filter (Regular S U p)).card + (exceptions S U p).card = U.card :=
    card_filter_add_card_filter_not _
  rw [reg,card_union_of_disjoint dis] at cnt
  have a := card_le_card xu
  have b := card_union_add_card_inter X Y
  change _ + 3 * X.card ≤ _
  omega

theorem many_slots (hU : S.ClosedUnderTriangles U) (hp : p ∈ U) :
    2 * (S.part U (S.color p)).card ≤
      (S.part U (!S.color p)).card + (starts S U p).card + 2 * degree S p + 4 := by
  classical
  let A := S.part U (S.color p)
  let B := S.part U (!S.color p)
  have pa : p ∈ S.part U (S.color p) := mem_filter.mpr ⟨hp,rfl⟩
  obtain ⟨F,hF,cond⟩ := start_count S pa
  let Y := fun q => B.filter fun z => Blocks S A p q z
  have dis : (F : Set (Fin n)).PairwiseDisjoint Y := by
    intro q hq x hx ne
    obtain ⟨qp,qa,_⟩ := cond q hq
    obtain ⟨xp,xa,_⟩ := cond x hx
    apply disjoint_left.mpr
    intro z hz hz'
    exact ne (one_blocker S qa xa qp.symm xp.symm
      (z := z) (mem_filter.mp hz).2 (mem_filter.mp hz').2)
  have total : ∑ q ∈ F, (Y q).card ≤ B.card := by
    rw [← card_biUnion dis]
    apply card_le_card
    intro z hz
    obtain ⟨q,_,h⟩ := mem_biUnion.mp hz
    exact (mem_filter.mp h).1
  have cost (q) (hq : q ∈ F) : 2 ≤ (Y q).card + (if q ∈ starts S U p then 1 else 0) := by
    obtain ⟨_,qa,miss,h⟩ := cond q hq
    obtain ⟨z,zb,r,hr,hz⟩ := full_blocker S hU pa qa miss h
    have yz : z ∈ Y q := mem_filter.mpr ⟨zb,r,hr,sector_signs S hr.2.1 hz⟩
    have pos := card_pos.mpr (show (Y q).Nonempty from ⟨z,yz⟩)
    by_cases small : (Y q).card ≤ 1
    · have good : q ∈ starts S U p := by
        refine mem_filter.mpr ⟨(mem_filter.mp qa).1,z,r,qa,hr.1,zb,hr.2.1,hz,?_⟩
        intro w wu qw wr
        have ne : S.color w ≠ S.color p := fun e =>
          hr.2.2 w (mem_filter.mpr ⟨wu,e⟩) qw wr
        have wc : S.color w = !S.color p := by
          cases h1 : S.color w <;> cases h2 : S.color p <;> simp_all
        exact card_le_one.mp small w
          (mem_filter.mpr ⟨mem_filter.mpr ⟨wu,wc⟩,r,hr,qw,wr⟩) z yz
      rw [if_pos good]
      omega
    · omega
  have sumBound := sum_le_sum cost
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul,
    mul_one] at sumBound
  have sz : (F.filter fun q => q ∈ starts S U p).card ≤ (starts S U p).card :=
    card_le_card (fun _ h => (mem_filter.mp h).2)
  unfold B at total
  omega

theorem split_colors (b : Bool) :
    (S.part U b).card + (S.part U (!b)).card = U.card := by
  have a : (S.part U true).card + (S.part U false).card = U.card := by
    simpa [Sample.part] using (card_filter_add_card_filter_not (s := U)
      (fun i => S.color i = true))
  cases b
  · exact (add_comm _ _).trans a
  · exact a

theorem count_by_color (f : Bool → ℕ) :
    ∑ i ∈ U, f (S.color i) =
      (S.part U true).card * f true + (S.part U false).card * f false := by
  rw [← sum_filter_add_sum_filter_not U (fun i => S.color i = true)]
  have neg : U.filter (fun i => ¬ S.color i = true) = S.part U false := by
    simp [Sample.part]
  rw [neg]
  exact congrArg₂ (· + ·)
    (sum_const_nat (fun i hi => congrArg f (mem_filter.mp hi).2))
    (sum_const_nat (fun i hi => congrArg f (mem_filter.mp hi).2))

/--
---
conclusion: Lax331100.Marks.angular_exceptions
---
Every good angular slot accounts for a different middle and a different end.
A sector with two or more blockers consumes at least two opposite targets.
On summing over centers the signed imbalance contribution is nonpositive.
-/
theorem angular_exceptions (hU : S.ClosedUnderTriangles U) :
    ∑ p ∈ U, (exceptions S U p).card ≤ 12 * (S.sides.card + U.card) := by
  have each (i) (hi : i ∈ U) :
      (exceptions S U i).card + 4*(S.part U (S.color i)).card ≤
        4*(S.part U (!S.color i)).card + 6*degree S i + 12 := by
    have := regular_count S U i
    have := many_slots S U i hU hi
    have := split_colors S U (S.color i)
    omega
  have h := sum_le_sum each
  simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at h
  have cnt : (arcs S).card ≤ 2 * S.sides.card := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have degrees : ∑ i ∈ U, degree S i ≤ 2 * S.sides.card := by
    unfold degree
    rw [sum_card_fiberwise_eq_card_filter (arcs S) U Prod.fst]
    exact (card_filter_le _ _).trans cnt
  have balance : ∑ i ∈ U, (S.part U (!S.color i)).card ≤
      ∑ i ∈ U, (S.part U (S.color i)).card := by
    rw [count_by_color S U (fun b => (S.part U (!b)).card),
      count_by_color S U (fun b => (S.part U b).card)]
    simp only [Bool.not_true, Bool.not_false]
    nlinarith [sq_nonneg (((S.part U true).card : ℤ) - (S.part U false).card)]
  omega

end Lax331100Proofs
