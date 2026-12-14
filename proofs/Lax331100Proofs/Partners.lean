import Lax331100Proofs.Cuts

namespace Lax331100Proofs.Direct
open Finset Lax331100.Geometry Lax331100.Hull Lax331100.Contacts
variable {n : ℕ} {S : Sample n} {a : Axes S} {d : Split a}
variable {P : Finset (Fin n)} {u v w x y : Fin n} {k : ℕ}

theorem close_cut (h : Apart a v P) (hu : u ∈ P) {s r : ℝ}
    (rim : Rim S P u x s) (sn : s = 1 ∨ s = -1)
    (pos : side S v w u r) (neg : ¬side S v w x r)
    (out : u ∉ outer a P k (v,a.idx v u / k)) :
    a.idx v w / k = a.idx v u / k ∧ u ∈ inner a P (v,w) := by
  classical
  rcases cut_between h hu rim.1 pos neg with ⟨l,b⟩ | ⟨l,b⟩
  · have le : a.idx v x / k ≤ a.idx v u / k := by
      by_contra e
      exact out (mem_union_left _ (mem_union_right _
        (mem_filter.mpr ⟨hu,le_rfl,x,s,rim,sn,e⟩)))
    exact ⟨le_antisymm ((Nat.div_le_div_right b).trans le) (Nat.div_le_div_right l.le),
      mem_union_left _ (mem_filter.mpr ⟨hu,l,x,s,rim,sn,b.not_gt⟩)⟩
  · have le : a.idx v u / k ≤ a.idx v x / k := by
      by_contra e
      exact out (mem_union_right _ (mem_filter.mpr ⟨hu,le_rfl,x,s,rim,sn,e⟩))
    exact ⟨le_antisymm (Nat.div_le_div_right l.le) (le.trans (Nat.div_le_div_right b)),
      mem_union_right _ (mem_filter.mpr ⟨hu,l,x,s,rim,sn,b.not_gt⟩)⟩

theorem form_exists {r : ℝ} (pos : side S v w u r) :
    ∃ F : Form, F.atPt (S.pt v) = 0 ∧ ∀ z, 0 < F.atPt (S.pt z) ↔ side S v w z r := by
  let A := -r*((S.pt w).2-(S.pt v).2)
  let B := r*((S.pt w).1-(S.pt v).1)
  have eq (z) : A*(S.pt z).1 + B*(S.pt z).2 - (A*(S.pt v).1 + B*(S.pt v).2) =
      r*D S v w z := by unfold A B D orient; ring
  have reg : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! h
    change 0 < r*D S v w u at pos
    rw [← eq,h.1,h.2] at pos; simp at pos
  refine ⟨⟨A,B,-(A*(S.pt v).1 + B*(S.pt v).2),reg⟩,by simp [Form.atPt],?_⟩
  intro z
  change 0 < _ + -_ ↔ 0 < r*D S v w z
  rw [← eq,sub_eq_add_neg]

def Partner (S : Sample n) (P : Finset (Fin n)) (u v : Fin n) :=
  ∀ x y, Corner S P u x y → D S u v x * D S u v y < 0 ∧
    ∃ F H : Form, F.atPt (S.pt u) = 0 ∧ F.atPt (S.pt x) ≤ 0 ∧ F.atPt (S.pt y) ≤ 0 ∧
      0 < F.atPt (S.pt v) ∧ H.atPt (S.pt v) = 0 ∧
      ∀ z, 0 < F.atPt (S.pt z) → H.atPt (S.pt z) ≤ 0

theorem partner_of_contact (h : Apart a v P) (hu : u ∈ P) (c : Contact S u v w)
    (out : u ∉ outer a P k (v,a.idx v u / k))
    (inn : a.idx v w / k = a.idx v u / k → u ∉ inner a P (v,w)) :
    Partner S P u v := by
  obtain ⟨f,s,t,pos,_,q,_,empty⟩ := c
  obtain ⟨F,zF,eF⟩ := form_exists q
  obtain ⟨H,zH,eH⟩ := form_exists pos
  have le (i r) (ri : Rim S P u i r) (rn : r = 1 ∨ r = -1) :
      F.atPt (S.pt i) ≤ 0 := by
    apply le_of_not_gt
    intro b
    have neg : ¬side S v w i s := fun g => empty i g ((eF i).mp b)
    obtain ⟨eq,bad⟩ := close_cut h hu ri rn pos neg out
    exact inn eq bad
  intro x y g
  refine ⟨split_at h hu g out,F,H,zF,le _ _ g.first (.inl rfl),le _ _ g.last (.inr rfl),
    (eF v).mpr q,zH,?_⟩
  exact fun z m => le_of_not_gt fun l => empty z ((eH z).mp l) ((eF z).mp m)

noncomputable def partners (S : Sample n) (P T : Finset (Fin n)) (u : Fin n) := by
  classical
  exact T.filter fun v => Partner S P u v

theorem partner_support (hp : Supported S P) (size : 3 ≤ P.card) (hu : u ∈ P)
    (T : Finset (Fin n)) : Supported S (partners S P T u) := by
  classical
  obtain ⟨x,y,c⟩ := corner_exists hp hu size
  intro v hv
  obtain ⟨_,F,H,a,b,d,_,zH,empty⟩ := (mem_filter.mp hv).2 x y c
  refine ⟨H,zH,?_⟩
  intro w hw
  obtain ⟨cut,G,_,e,f,g,pos,_⟩ := (mem_filter.mp hw).2 x y c
  exact empty w (Audit.exterior_sign c.turn.ne' cut e f g a b d pos)

end Lax331100Proofs.Direct
