import Lax331100.Direct
import Lax331100Proofs.Density

namespace Lax331100Proofs.Direct
open Finset Lax331100.Geometry Lax331100.Contacts
variable {n : ℕ} {S : Sample n} {a : Axes S}

theorem rebase (d : Split a) (hn : 0 < n) :
    ∃ Q : Sample n, SameData S Q ∧ Function.Injective (fun i => (Q.pt i).1) ∧
      (∀ i ∈ d.A, (Q.pt i).1 < 0) ∧ (∀ j ∈ d.B, 0 < (Q.pt j).1) ∧
      ∀ i j k, D S i j k = D Q i j k := by
  obtain ⟨i,hi,e⟩ := exists_max_image d.A a.x (card_pos.mp (by have := d.manyA; omega))
  obtain ⟨j,hj,f⟩ := exists_min_image d.B a.x (card_pos.mp (by have := d.manyB; omega))
  have g := d.sep i hi j hj
  let c := (a.x i + a.x j) / 2
  let P (p) : Point := (a.x p - c,a.y p)
  have eq (l m k) : D S l m k = orient (P l) (P m) (P k) := by
    rw [a.det]
    unfold orient P
    ring
  have one : Function.Injective (fun i => (P i).1) := by
    intro u v h
    exact a.inj (sub_left_inj.mp h)
  let Q : Sample n := ⟨P,S.color,fun _ _ h => one (congrArg Prod.fst h),
    fun l m k w r t => (eq l m k) ▸ S.gp _ _ _ w r t⟩
  refine ⟨Q,⟨fun _ _ => Iff.rfl,?_⟩,one,?_,?_,eq⟩
  · intro l m k t
    change Inside _ _ _ _ ↔ Inside (P l) (P m) (P k) (P t)
    unfold Inside
    rw [← eq,← eq,← eq]
  · intro p hp
    change a.x p - c < 0
    unfold c
    linarith [e _ hp]
  · intro p hp
    change 0 < a.x p - c
    unfold c
    linarith [f _ hp]

/--
---
conclusion: Lax331100.Direct.construction
---
Use the losses in the two orders and transfer the resulting pairs
to a coordinate system centered in the median gap.
-/
theorem construction : Construction := by
  refine ⟨32,by decide,?_⟩
  intro H _h
  let h := 4096+8*H
  refine ⟨25600*h,25600*h,by unfold h; omega,?_⟩
  intro n hn S thin _marks
  have big : 3 ≤ n := by unfold h at hn; omega
  obtain ⟨a⟩ := axes_exist S
  obtain ⟨d⟩ := split_exists a big
  obtain ⟨D⟩ := d.duo H h (by unfold h; omega) (by unfold h; omega) hn thin
  obtain ⟨Q,same,inj,l,r,eq⟩ := rebase d (by omega)
  have off (i) : (Q.pt i).1 ≠ 0 :=
    (d.all i).elim (fun w => (l i w).ne) (fun w => (r i w).ne')
  have transport (p y v) (c : Contact S p y v) : Contact Q p y v := by
    unfold Contact side at c ⊢
    unfold Lax331100Proofs.D at eq
    simpa only [← eq] using c
  refine ⟨Q,⟨D.E,D.M,fun i hi => ⟨l _ (mem_product.mp (D.pairs hi)).1,
    r _ (mem_product.mp (D.pairs hi)).2⟩,off,inj,?_⟩,same,D.dense,D.sparse⟩
  intro i hi
  obtain ⟨v,hv,c⟩ := D.left i hi
  exact ⟨v,hv,transport _ _ _ c⟩

/--
---
conclusion: Lax331100.Direct.two_way_contacts
---
For Proposition 5.1, discard pairs failing in either direction and use
the union of the two sets of ordered bases. The same E and M work for
both witnesses, with density at least 1/32 and base fraction at most 1/L.
-/
theorem two_way_contacts : Lax331100.Direct.TwoWayContacts := by
  intro L _
  let h := 4096 + 8*L
  refine ⟨25600*h, by unfold h; omega, ?_⟩
  intro n hn S thin inj A C sep cover ha hc
  let a : Axes S := ⟨fun i => (S.pt i).1, fun i => (S.pt i).2, inj,
    fun _ _ _ => rfl⟩
  let d : Split a := ⟨A, C, sep, cover, ha, hc⟩
  obtain ⟨D⟩ := d.duo L h (by unfold h; omega) (by unfold h; omega) hn thin
  exact ⟨D.E, D.M, D.pairs, D.dense, D.sparse, D.left, D.right⟩

end Lax331100Proofs.Direct
