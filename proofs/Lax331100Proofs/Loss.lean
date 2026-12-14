import Lax331100Proofs.Neighbors
import Lax331100Proofs.Repeated

namespace Lax331100Proofs.Direct
open Finset Lax331100.Geometry Lax331100.Marks Lax331100.Observations
variable {n : ℕ} {S : Sample n} {a : Axes S}

theorem union_est {α β : Type} [DecidableEq β] (F : Finset α) (g : α → Finset β)
    (c : ℕ) (h : ∀ i ∈ F, (g i).card ≤ c) :
    (F.biUnion g).card ≤ F.card * c := by
  apply card_biUnion_le.trans
  exact (sum_le_sum h).trans_eq (sum_const_nat (fun _ _ => rfl))

theorem estimate_arcs (S : Sample n) : (arcs S).card ≤ 2*S.sides.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)

theorem arcFree {p i : Fin n} (h : (p,i) ∉ arcs S) : Unused S i p := by
  exact ⟨fun g => h (mem_union_right _ (mem_image.mpr ⟨_,g,rfl⟩)),
    fun g => h (mem_union_left _ g)⟩

noncomputable def extremals (a : Axes S) (U : Finset (Fin n)) (p : Fin n) : Finset (Fin n) := by
  classical
  exact U.filter (Extreme a U p)

theorem extremes (a : Axes S) (U : Finset (Fin n)) (p : Fin n) :
    (extremals a U p).card ≤ 2 := by
  classical
  let L := fun i => ∀ j ∈ U, a.x p < a.x j → a.m p i ≤ a.m p j
  let R := fun i => ∀ j ∈ U, a.x p < a.x j → a.m p j ≤ a.m p i
  let s := extremals a U p
  have one (P : Fin n → Prop) [DecidablePred P]
      (h : ∀ i ∈ s, ∀ j ∈ s, P i → P j → a.m p i = a.m p j) :
      (s.filter P).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨si,pi⟩ := mem_filter.mp hi
    obtain ⟨sj,pj⟩ := mem_filter.mp hj
    have xi := (mem_filter.mp si).2.2.1
    have xj := (mem_filter.mp sj).2.2.1
    exact a.m_inj (fun e => xi.ne (congrArg a.x e)) (fun e => xj.ne (congrArg a.x e))
      (h _ si _ sj pi pj)
  have l := one L (fun i hi j hj pi pj => le_antisymm
    (pi j (mem_filter.mp hj).1 (mem_filter.mp hj).2.2.1)
    (pj i (mem_filter.mp hi).1 (mem_filter.mp hi).2.2.1))
  have r := one R (fun i hi j hj pi pj => le_antisymm
    (pj i (mem_filter.mp hi).1 (mem_filter.mp hi).2.2.1)
    (pi j (mem_filter.mp hj).1 (mem_filter.mp hj).2.2.1))
  have sub : s ⊆ s.filter L ∪ s.filter R := by
    intro i hi
    rcases (mem_filter.mp hi).2.2.2 with t | t
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,t⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,t⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add l r))

abbrev Edge (n : ℕ) := Fin n × Fin n
noncomputable def marks (S : Sample n) (U : Finset (Fin n)) : Finset (Edge n) :=
  U.biUnion fun p => {p} ×ˢ exceptions S U p

theorem marks_card (S : Sample n) (U : Finset (Fin n)) (h : S.ClosedUnderTriangles U) :
    (marks S U).card ≤ 12*(S.sides.card + n) := by
  have s : U.card ≤ n := by simpa using card_le_univ U
  have le : (marks S U).card ≤ ∑ p ∈ U, (exceptions S U p).card := by
    apply card_biUnion_le.trans
    simp
  exact le.trans ((angular_exceptions S U h).trans (by omega))

theorem unmarked {p i : Fin n} {U : Finset (Fin n)} (hp : p ∈ U) (hi : i ∈ U)
    (h : (p,i) ∉ marks S U) : Regular S U p i := by
  classical
  by_contra v
  exact h (mem_biUnion.mpr ⟨p,hp,mem_product.mpr ⟨mem_singleton.mpr rfl,mem_filter.mpr ⟨hi,v⟩⟩⟩)

namespace Zone
variable (Z : Zone a)

noncomputable def dirty : Finset (Edge n) := arcs S ∪ marks S Z.U ∪ marks S (Z.U \ Z.T)
noncomputable def near (e : Edge n) : Finset (Fin n) := by
  classical
  exact {e.2} ∪ univ.filter (Consecutive a Z.U e.1 e.2) ∪
    univ.filter (fun i => Consecutive a Z.U e.1 i e.2)

noncomputable def localLoss : Finset (Edge n) :=
  (Z.A.biUnion fun p => {p} ×ˢ extremals a Z.U p) ∪
  Z.dirty.biUnion (fun e => {e.1} ×ˢ Z.near e)

theorem local_bound : Z.localLoss.card ≤ 80 * (S.sides.card + n) := by
  classical
  have d : Z.dirty.card ≤ 26*(S.sides.card+n) := by
    have w := (card_union_le (arcs S ∪ marks S Z.U) (marks S (Z.U \ Z.T))).trans
      (Nat.add_le_add (card_union_le _ _) (marks_card S _ Z.prior))
    have l := estimate_arcs S
    have r := marks_card S _ Z.closed
    unfold dirty
    omega
  have m := union_est Z.A (fun p => {p} ×ˢ extremals a Z.U p) 2
    (fun p _ => by simpa using extremes a Z.U p)
  have q := union_est Z.dirty (fun e => {e.1} ×ˢ Z.near e) 3 (by
    intro e _
    simp only [card_product,card_singleton,one_mul]
    have l : (univ.filter (Consecutive a Z.U e.1 e.2)).card ≤ 1 :=
      card_le_one.mpr (fun _ i _ j => (mem_filter.mp i).2.next (mem_filter.mp j).2)
    have r : (univ.filter fun i => Consecutive a Z.U e.1 i e.2).card ≤ 1 :=
      card_le_one.mpr (fun _ i _ j => (mem_filter.mp i).2.prev (mem_filter.mp j).2)
    apply (card_union_le _ _).trans
    exact Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add (card_singleton _).le l)) r)
  have un : Z.A.card ≤ n := by simpa using card_le_univ Z.A
  exact (card_union_le _ _).trans ((Nat.add_le_add m q).trans (by omega))

variable {Z}
theorem pass_at {p j : Fin n} (hp : p ∈ Z.A) (hj : j ∈ Z.T)
    (ok : (p,j) ∉ Z.localLoss) :
    ∃ e, Z.Pass e ∧ ((p,j) = (e.1,e.2.1) ∨ (p,j) = (e.1,e.2.2)) := by
  classical
  have ju := Z.inc hj
  have pu := Z.sub hp
  have outside : p ∉ Z.T := fun m => (lt_irrefl _ (Z.apart _ hp _ m))
  have good (i) (hi : j ∈ Z.near (p,i)) : (p,i) ∉ Z.dirty :=
    fun d => ok (mem_union_right _ (mem_biUnion.mpr ⟨(p,i),d,mem_product.mpr
      ⟨mem_singleton.mpr rfl,hi⟩⟩))
  have free (i) (hi : j ∈ Z.near (p,i)) : Unused S i p :=
    arcFree (fun h => good i hi (mem_union_left _ (mem_union_left _ h)))
  have reg (i) (hi : j ∈ Z.near (p,i)) (u : i ∈ Z.U) : Regular S Z.U p i :=
    unmarked pu u (fun h => good i hi (mem_union_left _ (mem_union_right _ h)))
  rcases neighbors ju (Z.apart p hp j hj) with ex | ⟨i,k,l,r⟩
  · exact False.elim (ok (mem_union_left _ (mem_biUnion.mpr ⟨p,hp,mem_product.mpr
      ⟨mem_singleton.mpr rfl,mem_filter.mpr ⟨ju,ex⟩⟩⟩)))
  have ni : j ∈ Z.near (p,i) :=
    mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,l⟩))
  have nj : j ∈ Z.near (p,j) :=
    mem_union_left _ (mem_union_left _ (mem_singleton.mpr rfl))
  have nk : j ∈ Z.near (p,k) := mem_union_right _ (mem_filter.mpr ⟨mem_univ _,r⟩)
  have dif := different l.clear (reg i ni l.src)
  have dif' := different r.clear (reg j nj ju)
  by_cases it : i ∈ Z.T
  · exact ⟨(p,i,j),⟨hp,it,hj,l.lt,l.gap,dif,free i ni,free j nj⟩,.inr rfl⟩
  by_cases kt : k ∈ Z.T
  · exact ⟨(p,j,k),⟨hp,hj,kt,r.lt,r.gap,dif',free j nj,free k nk⟩,.inl rfl⟩
  have joined := l.join r Z.T it kt hj
  have re : Regular S (Z.U \ Z.T) p i := unmarked (mem_sdiff.mpr ⟨pu,outside⟩)
    joined.src (fun m => good i ni (mem_union_right _ m))
  have impossible := different joined.clear re
  exfalso
  revert dif dif' impossible
  generalize S.color i = x
  generalize S.color j = y
  generalize S.color k = z
  cases x <;> cases y <;> cases z <;> simp

end Zone
end Lax331100Proofs.Direct
