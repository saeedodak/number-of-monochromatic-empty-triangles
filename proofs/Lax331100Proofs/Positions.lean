import Lax331100Proofs.Density
import Mathlib.Order.Interval.Finset.Nat

namespace Lax331100Proofs.Direct
open Finset Lax331100.Geometry
abbrev Loc := ℕ × ℕ
def Near (p q : Loc) (k : ℕ) : Prop :=
  p.1 ≤ q.1+k ∧ q.1 ≤ p.1+k ∧ p.2 ≤ q.2+k ∧ q.2 ≤ p.2+k

namespace Near
variable {p q r : Loc} {k l : ℕ}
theorem symm (h : Near p q k) : Near q p k := ⟨h.2.1,h.1,h.2.2.2,h.2.2.1⟩
theorem refl (p : Loc) (k : ℕ) : Near p p k := by unfold Near; omega
theorem mono (h : Near p q k) (t : k ≤ l) : Near p q l := by unfold Near at *; omega
theorem trans (h : Near p q k) (t : Near q r l) : Near p r (k+l) := by
  unfold Near at *
  omega
end Near

def square (p : Loc) (k : ℕ) : Finset Loc :=
  Ico (p.1-k) (p.1+k+1) ×ˢ Ico (p.2-k) (p.2+k+1)

theorem mem_square {p q : Loc} {k : ℕ} : q ∈ square p k ↔ Near p q k := by
  simp only [square,mem_product,mem_Ico,Near]
  omega

theorem area (p : Loc) (k : ℕ) : (square p k).card ≤ (2*k+1)^2 := by
  rw [square,card_product,Nat.card_Ico,Nat.card_Ico,sq]
  exact Nat.mul_le_mul (by omega) (by omega)

variable {n : ℕ} {S : Sample n} {a : Axes S}
namespace Axes
variable (a : Axes S) {i j k : Fin n}

noncomputable def under (U : Finset (Fin n)) (i j : Fin n) : Finset (Fin n) := by
  classical
  exact U.filter fun w => a.b w (a.m i j) < a.b i (a.m i j)

theorem under_swap (U : Finset (Fin n)) (i j : Fin n) :
    a.under U i j = a.under U j i := by
  unfold under
  rw [a.symm j i,← a.meet]

theorem under_size (U : Finset (Fin n)) (i j : Fin n) :
    (a.under U i j).card ≤ n := by simpa using card_le_univ (a.under U i j)

def others (i : Fin n) := univ.erase i
noncomputable def idx (i j : Fin n) := index (others i) (a.m i) j
noncomputable def prior (i j : Fin n) : Finset (Fin n) := by
  classical
  exact (others i).filter fun w => a.m i w < a.m i j

theorem others_mem : j ∈ others i ↔ i ≠ j := by simp [others,ne_comm]
theorem idx_lt (h : i ≠ j) : a.idx i j < n - 1 := by
  have t := index_bound (a.m i) (others_mem.mpr h)
  simpa [idx,others,card_erase_of_mem] using t

theorem idx_injective (h : i ≠ j) (g : i ≠ k) (e : a.idx i j = a.idx i k) : j = k :=
  index_inj (x := a.m i) (U := others i)
    (fun _ x _ y u => a.m_inj (others_mem.mp x) (others_mem.mp y) u)
    (others_mem.mpr h) (others_mem.mpr g) e

theorem idx_order (h : i ≠ j) (g : i ≠ k) :
    a.idx i j < a.idx i k ↔ a.m i j < a.m i k := by
  constructor
  · intro l
    rcases lt_trichotomy (a.m i j) (a.m i k) with t | t | t
    · exact t
    · rw [a.m_inj h g t] at l; exact False.elim (lt_irrefl _ l)
    · exact False.elim (l.not_gt (index_lt (others_mem.mpr g) t))
  · exact index_lt (others_mem.mpr h)

theorem under_close (U : Finset (Fin n)) (i j k : Fin n)
    (le : a.m i j ≤ a.m i k) (_jk : i ≠ j) (ik : i ≠ k) :
    (a.under U i j).card ≤ (a.under U i k).card + (a.idx i k - a.idx i j) + 1 ∧
    (a.under U i k).card ≤ (a.under U i j).card + (a.idx i k - a.idx i j) + 1 := by
  classical
  let T := insert k (a.prior i k \ a.prior i j)
  have size : T.card ≤ a.idx i k - a.idx i j + 1 := by
    have sub : a.prior i j ⊆ a.prior i k := by
      intro w hw
      obtain ⟨m,l⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨m,l.trans_le le⟩
    exact (card_insert_le _ _).trans (by rw [card_sdiff_of_subset sub]; exact le_rfl)
  have mid (w) (iw : i ≠ w) (r : a.m i j ≤ a.m i w) (s : a.m i w ≤ a.m i k) :
      w ∈ T := by
    rcases s.eq_or_lt with e | e
    · exact mem_insert.mpr (.inl (a.m_inj iw ik e))
    · exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_filter.mpr ⟨others_mem.mpr iw,e⟩,
        fun h => r.not_gt (mem_filter.mp h).2⟩)
  have same (w) (no : w ∉ T) : w ∈ a.under U i j ↔ w ∈ a.under U i k := by
    unfold under
    rw [mem_filter,mem_filter]
    by_cases iw : i = w
    · simp [iw]
    have ext : a.m i w < a.m i j ∨ a.m i k < a.m i w := by
      by_contra! h
      exact no (mid _ iw h.1 h.2)
    rcases lt_or_gt_of_ne (a.inj.ne iw) with l | l
    · rw [← a.below l,← a.below l]
      rcases ext with g | g
      · simp [g,g.trans_le le]
      · simp [g.not_gt,(le.trans_lt g).not_gt]
    · rw [← a.above l,← a.above l,a.symm w i]
      rcases ext with g | g
      · simp [g.not_gt,(g.trans_le le).not_gt]
      · simp [g,le.trans_lt g]
  have sub1 : a.under U i j ⊆ a.under U i k ∪ T := by
    intro w h
    exact mem_union.mpr (or_iff_not_imp_right.mpr (fun x => (same _ x).mp h))
  have sub2 : a.under U i k ⊆ a.under U i j ∪ T := by
    intro w h
    exact mem_union.mpr (or_iff_not_imp_right.mpr (fun x => (same _ x).mpr h))
  have l := (card_le_card sub1).trans (card_union_le _ _)
  have r := (card_le_card sub2).trans (card_union_le _ _)
  omega

end Axes

namespace Split
variable (d : Split a)
noncomputable def atPair (i j : Fin n) : Loc :=
  ((a.under d.A i j).card,(a.under d.B i j).card)
noncomputable def pos (e : Edge n) : Loc := d.atPair e.1 e.2

theorem swap (i j : Fin n) : d.atPair i j = d.atPair j i := by
  unfold atPair
  rw [a.under_swap _ i j,a.under_swap d.B i j]

theorem step {i j k : Fin n} {r : ℕ} (hj : i ≠ j) (hk : i ≠ k)
    (l : a.idx i j ≤ a.idx i k+r) (u : a.idx i k ≤ a.idx i j+r) :
    Near (d.atPair i j) (d.atPair i k) (r+1) := by
  simp only [atPair,Near]
  rcases le_total (a.m i j) (a.m i k) with h | h
  · have x := a.under_close d.A i j k h hj hk
    have y := a.under_close d.B i j k h hj hk
    omega
  · have x := a.under_close d.A i k j h hk hj
    have y := a.under_close d.B i k j h hk hj
    omega

theorem rank_select {U : Finset (Fin n)} {i j k l : Fin n}
    (hi : i ∈ U) (same : (a.under U i j).card = (a.under U k l).card) :
    ∃ r ∈ U, a.b r (a.m i j) ≤ a.b i (a.m i j) ∧ a.b k (a.m k l) ≤ a.b r (a.m k l) := by
  classical
  by_contra! h
  have sub : a.under U i j ⊂ a.under U k l := by
    constructor
    · intro w hw
      obtain ⟨m,v⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨m,h w m v.le⟩
    · intro sub
      exact lt_irrefl _ (mem_filter.mp (sub (mem_filter.mpr ⟨hi,h i hi le_rfl⟩))).2
  exact same.not_lt (card_lt_card sub)

theorem rising {i j k l : Fin n} (ka : k ∈ d.A) (jb : j ∈ d.B)
    (eq : d.atPair i j = d.atPair k l) (t : a.m i j < a.m k l) : False := by
  have f : (a.under d.A i j).card = (a.under d.A k l).card :=
    congrArg (fun p : Loc => p.1) eq
  have g : (a.under d.B k l).card = (a.under d.B i j).card :=
    congrArg (fun p : Loc => p.2) eq.symm
  obtain ⟨u,hu,x,y⟩ := rank_select ka f.symm
  rw [a.under_swap d.B i j] at g
  obtain ⟨v,hv,m,r⟩ := rank_select jb g.symm
  rw [a.symm j i,← a.meet i j] at m
  have w := a.rise (d.sep u hu v hv) t
  linarith

theorem pos_inj : Set.InjOn d.pos (↑(d.A ×ˢ d.B)) := by
  classical
  rintro ⟨i,j⟩ h ⟨k,l⟩ g eq
  obtain ⟨ia,jb⟩ := mem_product.mp h
  obtain ⟨ka,lb⟩ := mem_product.mp g
  have tm : a.m i j = a.m k l := le_antisymm (le_of_not_gt (d.rising ia lb eq.symm))
    (le_of_not_gt (d.rising ka jb eq))
  have f : (a.under d.A i j).card = (a.under d.A k l).card :=
    congrArg (fun p : Loc => p.1) eq
  obtain ⟨_,_,u,v⟩ := rank_select ia f
  obtain ⟨_,_,w,x⟩ := rank_select ka f.symm
  rw [← tm] at v w
  have height : a.b i (a.m i j) = a.b k (a.m i j) := le_antisymm (x.trans w) (v.trans u)
  have ij : i ≠ j := fun t => (d.sep i ia j jb).ne (congrArg a.x t)
  have kj : k ≠ j := fun t => (d.sep k ka j jb).ne (congrArg a.x t)
  have ik : i = k := by
    by_contra ne
    exact kj (a.m_inj ne ij ((a.meet_iff ne).mp height))
  subst k
  exact Prod.ext rfl (a.m_inj ij (fun t => (d.sep i ia l lb).ne (congrArg a.x t)) tm)

end Split
end Lax331100Proofs.Direct
