import Lax331100.Fan
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Lax331100Proofs
open Finset Lax331100.Geometry

variable {n : ℕ} (S : Sample n)

theorem cyc (a b c : Point) : orient a b c = orient b c a := by
  unfold orient
  ring

theorem flip (a b c : Point) : orient a b c = -orient b a c := by
  unfold orient
  ring

theorem rotateInside {a b c z : Point} (h : Inside a b c z) : Inside b c a z := by
  rcases h with ⟨i,j,k⟩ | ⟨i,j,k⟩
  · exact .inl ⟨j,k,i⟩
  · exact .inr ⟨j,k,i⟩

theorem reverseInside {a b c z : Point} (h : Inside a b c z) : Inside a c b z := by
  unfold Inside
  rw [flip a c z, flip c b z, flip b a z]
  rcases h with ⟨i,j,k⟩ | ⟨i,j,k⟩
  · exact .inr ⟨neg_neg_of_pos k, neg_neg_of_pos j, neg_neg_of_pos i⟩
  · exact .inl ⟨neg_pos.mpr k, neg_pos.mpr j, neg_pos.mpr i⟩

noncomputable def arcs := S.sides ∪ S.sides.image Prod.swap

theorem sortedArcs {i j k : Fin n} (hij : i < j) (hjk : j < k)
    (a : S.color i = S.color j) (b : S.color j = S.color k)
    (e : ∀ l, ¬ Inside (S.pt i) (S.pt j) (S.pt k) (S.pt l)) :
    (i,j) ∈ arcs S ∧ (i,k) ∈ arcs S ∧ (j,k) ∈ arcs S ∧
    (j,i) ∈ arcs S ∧ (k,i) ∈ arcs S ∧ (k,j) ∈ arcs S := by
  classical
  have ht : (i,j,k) ∈ S.triangles := mem_filter.mpr ⟨mem_univ _,hij,hjk,a,b,e⟩
  have both (u v : Fin n) (hu : (u,v) ∈ Sample.edges (i,j,k)) :
      (u,v) ∈ arcs S ∧ (v,u) ∈ arcs S := by
    have hh : (u,v) ∈ S.sides := mem_biUnion.mpr ⟨_,ht,hu⟩
    exact ⟨mem_union_left _ hh, mem_union_right _ (mem_image.mpr ⟨_,hh,rfl⟩)⟩
  have ab := both i j (by simp [Sample.edges])
  have ac := both i k (by simp [Sample.edges])
  have bc := both j k (by simp [Sample.edges])
  exact ⟨ab.1,ac.1,bc.1,ab.2,ac.2,bc.2⟩

abbrev D (i j k : Fin n) := orient (S.pt i) (S.pt j) (S.pt k)

theorem side_of_empty {i j k : Fin n} (pos : 0 < D S i j k)
    (a : S.color i = S.color j) (b : S.color j = S.color k)
    (e : ∀ l, ¬ Inside (S.pt i) (S.pt j) (S.pt k) (S.pt l)) :
    (i,j) ∈ arcs S := by
  have ij : i ≠ j := by rintro rfl; simp [D,orient] at pos
  have jk : j ≠ k := by rintro rfl; simp [D,orient,mul_comm] at pos
  have ik : i ≠ k := by rintro rfl; simp [D,orient] at pos
  rcases lt_or_gt_of_ne ij with x | x
  · rcases lt_or_gt_of_ne jk with y | y
    · exact (sortedArcs S x y a b e).1
    rcases lt_or_gt_of_ne ik with z | z
    · exact (sortedArcs S z y (a.trans b) b.symm
        (fun l h => e l (reverseInside h))).2.1
    · exact (sortedArcs S z x (a.trans b).symm a
        (fun l h => e l (rotateInside h))).2.2.1
  · rcases lt_or_gt_of_ne ik with z | z
    · exact (sortedArcs S x z a.symm (a.trans b)
        (fun l h => e l (reverseInside (rotateInside h)))).2.2.2.1
    rcases lt_or_gt_of_ne jk with y | y
    · exact (sortedArcs S y z b (a.trans b).symm
        (fun l h => e l (rotateInside (rotateInside h)))).2.2.2.2.1
    · exact (sortedArcs S y x b.symm a.symm
        (fun l h => e l (rotateInside (reverseInside h)))).2.2.2.2.2

-- Two nested positive sectors. All determinants have the same origin p.
theorem nest {p q w x r : Fin n}
    (qw : 0 < D S p q w) (qx : 0 < D S p q x) (wr : 0 < D S p w r)
    (qr : 0 < D S p q r) (xw : 0 < D S p x w) : 0 < D S p x r := by
  have h : D S p q w * D S p x r =
      D S p q x * D S p w r + D S p q r * D S p x w := by
    unfold D orient
    ring
  exact pos_of_mul_pos_right (h.symm ▸ add_pos (mul_pos qx wr) (mul_pos qr xw) :
    0 < D S p q w * D S p x r) qw.le

def Clear (A : Finset (Fin n)) (p q r : Fin n) : Prop :=
  r ∈ A ∧ 0 < D S p q r ∧ ∀ x ∈ A, 0 < D S p q x → ¬ 0 < D S p x r

theorem successor {A : Finset (Fin n)} {p q : Fin n}
    (h : ∃ r ∈ A, 0 < D S p q r) : ∃ r, Clear S A p q r := by
  classical
  let sector := fun r => A.filter fun x => 0 < D S p q x ∧ 0 < D S p x r
  let candidates := A.filter fun r => 0 < D S p q r
  obtain ⟨a,ha,pa⟩ := h
  obtain ⟨r,hr,hmin⟩ := exists_min_image candidates (fun r => (sector r).card)
    ⟨a,mem_filter.mpr ⟨ha,pa⟩⟩
  obtain ⟨ra,qr⟩ := mem_filter.mp hr
  refine ⟨r,ra,qr,?_⟩
  intro w wa qw wr
  have ss : sector w ⊂ sector r := by
    constructor
    · intro x hx
      obtain ⟨xa,qx,xw⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨xa,qx,nest S qw qx wr qr xw⟩
    · intro hsub
      have hw := hsub (show w ∈ sector r from mem_filter.mpr ⟨wa,qw,wr⟩)
      have := (mem_filter.mp hw).2.2
      simp [D,orient,mul_comm] at this
  exact (not_lt.mpr (hmin w (mem_filter.mpr ⟨wa,qw⟩))) (card_lt_card ss)

theorem sector_signs {p q r z : Fin n} (pos : 0 < D S p q r)
    (h : Inside (S.pt p) (S.pt q) (S.pt r) (S.pt z)) :
    0 < D S p q z ∧ 0 < D S p z r := by
  have total : D S p q r = D S p q z + D S q r z + D S r p z := by
    unfold D orient
    ring
  unfold D at *
  rcases h with ⟨a,b,c⟩ | ⟨a,b,c⟩
  · exact ⟨a, by rw [cyc (S.pt r) (S.pt p) (S.pt z)] at c; exact c⟩
  · linarith

def Blocks (A : Finset (Fin n)) (p q z : Fin n) : Prop :=
  ∃ r, Clear S A p q r ∧ 0 < D S p q z ∧ 0 < D S p z r

theorem turn {p q x : Fin n} (pq : p ≠ q) (px : p ≠ x) (qx : q ≠ x) :
    0 < D S p q x ∨ 0 < D S p x q := by
  rcases lt_or_gt_of_ne (S.gp p q x pq qx px.symm) with h | h
  · right
    unfold D
    rw [cyc, flip, ← cyc (S.pt p) (S.pt q) (S.pt x)]
    exact neg_pos.mpr h
  · exact .inl h

theorem excl {A : Finset (Fin n)} {p q x z : Fin n} (hx : x ∈ A)
    (bq : Blocks S A p q z) (bx : Blocks S A p x z) : ¬ 0 < D S p q x := by
  obtain ⟨r,⟨_,qr,empty⟩,qz,zr⟩ := bq
  obtain ⟨_,_,xz,_⟩ := bx
  intro qx
  exact empty x hx qx (nest S qz qx zr qr xz)

theorem one_blocker {A : Finset (Fin n)} {p q x z : Fin n}
    (hq : q ∈ A) (hx : x ∈ A) (pq : p ≠ q) (px : p ≠ x)
    (bq : Blocks S A p q z) (bx : Blocks S A p x z) : q = x := by
  by_contra qx
  exact (turn S pq px qx).elim (excl S hx bq bx) (excl S hq bx bq)

theorem full_blocker {U : Finset (Fin n)} {b : Bool} (hU : S.ClosedUnderTriangles U)
    {p q : Fin n} (hp : p ∈ S.part U b) (hq : q ∈ S.part U b)
    (miss : (p,q) ∉ arcs S) (h : ∃ r ∈ S.part U b, 0 < D S p q r) :
    ∃ z ∈ S.part U (!b), ∃ r, Clear S (S.part U b) p q r ∧
      Inside (S.pt p) (S.pt q) (S.pt r) (S.pt z) := by
  obtain ⟨r,hr⟩ := successor S h
  obtain ⟨pu,pc⟩ := mem_filter.mp hp
  obtain ⟨qu,qc⟩ := mem_filter.mp hq
  obtain ⟨ru,rc⟩ := mem_filter.mp hr.1
  have nh : ¬ ∀ z, ¬ Inside (S.pt p) (S.pt q) (S.pt r) (S.pt z) :=
    fun e => miss (side_of_empty S hr.2.1 (pc.trans qc.symm) (qc.trans rc.symm) e)
  obtain ⟨z,hz⟩ := Classical.not_forall.mp nh
  have hz' := Classical.byContradiction hz
  have zu := hU pu qu ru hz'
  obtain ⟨qz,zr⟩ := sector_signs S hr.2.1 hz'
  have ne : S.color z ≠ b :=
    fun eq => hr.2.2 z (mem_filter.mpr ⟨zu,eq⟩) qz zr
  have zc : S.color z = !b := by cases b <;> cases he : S.color z <;> simp_all
  exact ⟨z,mem_filter.mpr ⟨zu,zc⟩,r,hr,hz'⟩

theorem find_blocker {U : Finset (Fin n)} {b : Bool} (hU : S.ClosedUnderTriangles U)
    {p q : Fin n} (hp : p ∈ S.part U b) (hq : q ∈ S.part U b)
    (miss : (p,q) ∉ arcs S) (h : ∃ r ∈ S.part U b, 0 < D S p q r) :
    ∃ z ∈ S.part U (!b), Blocks S (S.part U b) p q z := by
  obtain ⟨z,hz,r,hr,h⟩ := full_blocker S hU hp hq miss h
  exact ⟨z,hz,r,hr,sector_signs S hr.2.1 h⟩

noncomputable def degree (p : Fin n) := ((arcs S).filter fun a => a.1 = p).card

theorem start_count {U : Finset (Fin n)} {b : Bool} 
    {p : Fin n} (hp : p ∈ S.part U b) :
    ∃ F : Finset (Fin n), (S.part U b).card ≤ F.card + degree S p + 2 ∧
      ∀ q ∈ F, q ≠ p ∧ q ∈ S.part U b ∧ (p,q) ∉ arcs S ∧
        ∃ r ∈ S.part U b, 0 < D S p q r := by
  classical
  let A := S.part U b
  let R := A.erase p
  let V := R.filter fun q => (p,q) ∈ arcs S
  let W := R.filter fun q => (p,q) ∉ arcs S
  let E := W.filter fun q => ¬ ∃ r ∈ A, 0 < D S p q r
  let F := W.filter fun q => ∃ r ∈ A, 0 < D S p q r
  have vw : V.card + W.card = R.card := card_filter_add_card_filter_not _
  have fe : F.card + E.card = W.card := card_filter_add_card_filter_not _
  have va : V.card ≤ degree S p := by
    apply card_le_card_of_injOn (fun q => (p,q))
    · intro q hq
      exact mem_filter.mpr ⟨(mem_filter.mp hq).2,rfl⟩
    · intro _ _ _ _ h
      exact congrArg Prod.snd h
  have ec : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro q hq x hx
    obtain ⟨qw,nq⟩ := mem_filter.mp hq
    obtain ⟨xw,nx⟩ := mem_filter.mp hx
    obtain ⟨qp,qa⟩ := mem_erase.mp (mem_filter.mp qw).1
    obtain ⟨xp,xa⟩ := mem_erase.mp (mem_filter.mp xw).1
    by_contra qx
    rcases turn S qp.symm xp.symm qx with h | h
    · exact nq ⟨x,xa,h⟩
    · exact nx ⟨q,qa,h⟩
  have rr : R.card = (S.part U b).card - 1 := card_erase_of_mem hp
  refine ⟨F,by omega,?_⟩
  intro q hq
  obtain ⟨qw,h⟩ := mem_filter.mp hq
  obtain ⟨qr,miss⟩ := mem_filter.mp qw
  obtain ⟨qp,qa⟩ := mem_erase.mp qr
  exact ⟨qp,qa,miss,h⟩

theorem at_vertex {U : Finset (Fin n)} {b : Bool} (hU : S.ClosedUnderTriangles U)
    {p : Fin n} (hp : p ∈ S.part U b) :
    (S.part U b).card ≤ degree S p + ((S.part U (!b)).card + 2) := by
  classical
  let A := S.part U b
  obtain ⟨F,cnt,cond⟩ := start_count S hp
  have mark (q : ↥F) : q.val ≠ p ∧ q.val ∈ A :=
    ⟨(cond q q.property).1,(cond q q.property).2.1⟩
  have choose_z (q : ↥F) : ∃ z : ↥(S.part U (!b)), Blocks S A p q.val z.val := by
    obtain ⟨_,_,miss,h⟩ := cond q q.property
    obtain ⟨z,hz,hb⟩ := find_blocker S hU hp (mark q).2 miss h
    exact ⟨⟨z,hz⟩,hb⟩
  let f := fun q => Classical.choose (choose_z q)
  have fz (q) : Blocks S A p q.val (f q).val := Classical.choose_spec (choose_z q)
  have fc : F.card ≤ (S.part U (!b)).card := by
    apply card_le_card_of_injective (f := f)
    intro q x he
    have hh := fz q
    rw [he] at hh
    exact Subtype.ext (one_blocker S (mark q).2 (mark x).2
      (mark q).1.symm (mark x).1.symm hh (fz x))
  omega

/--
---
conclusion: Lax331100.Fan.discrepancy
---
For each vertex assign each ray to a side, to a different blocking
point of the other color, or to the unique possible gap of at least
a half-turn. Sum the resulting degree bounds.
-/
theorem discrepancy (U : Finset (Fin n)) (b : Bool) (hU : S.ClosedUnderTriangles U) :
    (S.part U b).card ^ 2 ≤ 2 * S.sides.card +
      (S.part U b).card * ((S.part U (!b)).card + 2) := by
  let A := S.part U b
  have cnt : (arcs S).card ≤ 2 * S.sides.card := by
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  have degrees : ∑ p ∈ A, degree S p ≤ 2 * S.sides.card := by
    unfold degree
    rw [sum_card_fiberwise_eq_card_filter (arcs S) A Prod.fst]
    exact (card_filter_le _ _).trans cnt
  have h : ∑ _p ∈ A, A.card ≤ ∑ p ∈ A, (degree S p + ((S.part U (!b)).card + 2)) :=
    sum_le_sum (fun _p hp => at_vertex S hU hp)
  rw [sum_add_distrib, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at h
  rw [sq]
  exact h.trans (Nat.add_le_add_right degrees _)

end Lax331100Proofs
