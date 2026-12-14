import Lax331100Proofs.Passage

namespace Lax331100Proofs.Direct
open Finset Lax331100.Geometry Lax331100.Observations
variable {n : ℕ} {S : Sample n} {a : Axes S}

namespace Zone
variable (Z : Zone a) (i : Fin n)
noncomputable def cuts := Z.T ∪ (univ.filter fun p => (i,p) ∈ arcs S)
noncomputable def bin (t : ℝ) : ℕ := by
  classical
  exact ((Z.cuts i).filter fun z => a.m i z < t).card
noncomputable def start (e : Step n) := (e.2.1,Z.bin e.2.1 (lo a e))
noncomputable def finish (e : Step n) := (e.2.2,Z.bin e.2.2 (hi a e))

theorem mono {s t : ℝ} (h : s ≤ t) : Z.bin i s ≤ Z.bin i t := by
  classical
  apply card_le_card
  intro z hz
  obtain ⟨w,l⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨w,l.trans_le h⟩

theorem no_cut {s t : ℝ} (h : Z.bin i s = Z.bin i t) {z : Fin n} (hz : z ∈ Z.cuts i)
    (l : a.m i z < t) (u : s ≤ a.m i z) : False := by
  classical
  apply h.not_lt
  apply card_lt_card
  constructor
  · intro j hj
    obtain ⟨v,e⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨v,e.trans (u.trans_lt l)⟩
  · intro sub
    exact u.not_gt (mem_filter.mp (sub (mem_filter.mpr ⟨hz,l⟩))).2

theorem off (p : Fin n) (hp : p ∈ Z.A) (hi : i ∈ Z.T) (clean : Unused S i p)
    {z : Fin n} (hz : z ∈ Z.cuts i) (zi : z ≠ i) : a.m p i ≠ a.m i z := by
  rw [a.symm p i]
  intro eq
  have pi : i ≠ p := fun e => (Z.apart _ hp _ hi).ne (congrArg a.x e.symm)
  have e := a.m_inj pi zi.symm eq
  rw [← e] at hz
  exact (mem_union.mp hz).elim (fun t => lt_irrefl _ (Z.apart _ hp _ t))
    (fun t => Observations.not_arc S clean (mem_filter.mp t).2)

theorem signs {p q z : Fin n} (hp : p ∈ Z.A) (hq : q ∈ Z.A) (hi : i ∈ Z.T)
    (c : Unused S i p) (d : Unused S i q) (hz : z ∈ Z.cuts i) (zi : z ≠ i)
    (h : Z.bin i (a.m p i) = Z.bin i (a.m q i)) :
    (a.b z (a.m p i) < a.b i (a.m p i) ∧ a.b z (a.m q i) < a.b i (a.m q i)) ∨
    (a.b i (a.m p i) < a.b z (a.m p i) ∧ a.b i (a.m q i) < a.b z (a.m q i)) := by
  have same : (a.m p i < a.m i z ∧ a.m q i < a.m i z) ∨
      (a.m i z < a.m p i ∧ a.m i z < a.m q i) := by
    rcases lt_or_gt_of_ne (Z.off i p hp hi c hz zi) with x | x <;>
      rcases lt_or_gt_of_ne (Z.off i q hq hi d hz zi) with y | y
    · exact .inl ⟨x,y⟩
    · exact False.elim (Z.no_cut i h hz y x.le)
    · exact False.elim (Z.no_cut i h.symm hz x y.le)
    · exact .inr ⟨x,y⟩
  rcases lt_or_gt_of_ne (a.inj.ne zi) with e | e
  · rw [a.symm i z] at same
    rcases same with ⟨v,w⟩ | ⟨v,w⟩
    · exact .inl ⟨(a.above e).mp v,(a.above e).mp w⟩
    · exact .inr ⟨(a.below e).mp v,(a.below e).mp w⟩
  · rcases same with ⟨v,w⟩ | ⟨v,w⟩
    · exact .inr ⟨(a.above e).mp v,(a.above e).mp w⟩
    · exact .inl ⟨(a.below e).mp v,(a.below e).mp w⟩

variable {Z i} {e f g : Step n}

namespace Pass
theorem start_lower (h : Z.Pass e) (k : Z.Pass f) (s : Z.start e = Z.start f) :
    Z.lower e = Z.lower f := by
  classical
  have x : e.2.1 = f.2.1 := congrArg (fun w : Fin n × ℕ => w.1) s
  have eq : Z.bin e.2.1 (a.m e.1 e.2.1) = Z.bin f.2.1 (a.m f.1 f.2.1) := congrArg Prod.snd s
  have c := k.clean1
  rw [← x] at eq c
  ext j
  by_cases ne : j = e.2.1
  · exact iff_of_true (ne.symm ▸ h.lowerLeft) (by rw [ne,x]; exact k.lowerLeft)
  by_cases u : j ∈ Z.T
  · have same := Z.signs _ h.row k.row h.fst h.clean1 c (mem_union_left _ u) ne eq
    rw [← a.meet e.1 e.2.1,← a.meet f.1 e.2.1] at same
    unfold lower; rw [mem_filter,mem_filter,lo,lo,← x]; simp only [u,true_and]
    rcases same with ⟨l,r⟩ | ⟨l,r⟩
    · exact iff_of_true ((a.below (Z.apart _ h.row _ u)).mpr l).le
        ((a.below (Z.apart _ k.row _ u)).mpr r).le
    · exact iff_of_false ((a.above (Z.apart _ h.row _ u)).mpr l).not_ge
        ((a.above (Z.apart _ k.row _ u)).mpr r).not_ge
  · simp [lower,u]

theorem finish_lower (h : Z.Pass e) (k : Z.Pass f) (s : Z.finish e = Z.finish f) :
    Z.lower e = Z.lower f := by
  have x : e.2.2 = f.2.2 := congrArg (fun w : Fin n × ℕ => w.1) s
  have eq : Z.bin e.2.2 (a.m e.1 e.2.2) = Z.bin f.2.2 (a.m f.1 f.2.2) := congrArg Prod.snd s
  have c := k.clean2
  rw [← x] at eq c
  ext j
  by_cases ne : j = e.2.2
  · exact iff_of_false (by rw [ne]; exact h.lowerRight) (by rw [ne,x]; exact k.lowerRight)
  by_cases u : j ∈ Z.T
  · have same := Z.signs _ h.row k.row h.snd h.clean2 c (mem_union_left _ u) ne eq
    rw [← a.meet e.1 e.2.2,← a.meet f.1 e.2.2] at same
    rw [h.part u,k.part u,hi,hi,← x]
    rcases same with ⟨l,r⟩ | ⟨l,r⟩
    · exact iff_of_true ((a.below (Z.apart _ h.row _ u)).mpr l)
        ((a.below (Z.apart _ k.row _ u)).mpr r)
    · exact iff_of_false ((a.above (Z.apart _ h.row _ u)).mpr l).not_gt
        ((a.above (Z.apart _ k.row _ u)).mpr r).not_gt
  · simp [lower,u]

theorem start_between (h : Z.Pass e) (k : Z.Pass f) (l : Z.Pass g)
    (ef : Z.lower e = Z.lower f) (u : lo a e ≤ lo a f) (v : lo a f ≤ lo a g)
    (eq : Z.start e = Z.start g) : Z.start f = Z.start g := by
  have x : e.2.1 = g.2.1 := congrArg (fun w : Fin n × ℕ => w.1) eq
  have y := h.start_interval k l ef (h.start_lower l eq) u v x
  have t : Z.bin e.2.1 (lo a e) = Z.bin g.2.1 (lo a g) := congrArg Prod.snd eq
  unfold start
  rw [← x] at t
  rw [← y,← x]
  exact Prod.ext rfl (le_antisymm (Z.mono _ v) (t.symm.le.trans (Z.mono _ u)))

theorem finish_between (h : Z.Pass e) (k : Z.Pass f) (l : Z.Pass g)
    (ef : Z.lower e = Z.lower f) (u : lo a e ≤ lo a f) (v : lo a f ≤ lo a g)
    (eq : Z.finish e = Z.finish g) : Z.finish f = Z.finish g := by
  have eg := h.finish_lower l eq
  have l1 := (h.order_le k ef).mp u
  have l2 := (k.order_le l (ef.symm.trans eg)).mp v
  have x : e.2.2 = g.2.2 := congrArg (fun w : Fin n × ℕ => w.1) eq
  have y := h.end_interval k l ef eg l1 l2 x
  have t : Z.bin e.2.2 (hi a e) = Z.bin g.2.2 (hi a g) := congrArg Prod.snd eq
  unfold finish
  rw [← x] at t
  rw [← y,← x]
  exact Prod.ext rfl (le_antisymm (Z.mono _ l2) (t.symm.le.trans (Z.mono _ l1)))

end Pass

def Prior (Z : Zone a) (e f : Step n) :=
  Z.Pass f ∧ lo a f < lo a e

def FirstAt (Z : Zone a) (key : Step n → Fin n × ℕ) (e : Step n) :=
  Z.Pass e ∧ ¬∃ f, Z.Prior e f ∧ key f = key e

theorem repeat_or_first (h : Z.Pass e) :
    (∃ f, Z.Prior e f ∧ Z.start f = Z.start e ∧ Z.finish f = Z.finish e) ∨
      Z.FirstAt Z.start e ∨ Z.FirstAt Z.finish e := by
  by_cases n1 : ∃ f, Z.Prior e f ∧ Z.start f = Z.start e
  · by_cases n2 : ∃ g, Z.Prior e g ∧ Z.finish g = Z.finish e
    · obtain ⟨f,⟨k,u⟩,s⟩ := n1
      obtain ⟨g,⟨l,v⟩,t⟩ := n2
      have eq := (k.start_lower h s).trans (l.finish_lower h t).symm
      rcases le_total (lo a f) (lo a g) with d | d
      · exact .inl ⟨g,⟨l,v⟩,k.start_between l h eq d v.le s,t⟩
      · exact .inl ⟨f,⟨k,u⟩,s,l.finish_between k h eq.symm d u.le t⟩
    · exact .inr (.inr ⟨h,n2⟩)
  · exact .inr (.inl ⟨h,n1⟩)

end Zone
end Lax331100Proofs.Direct
