import Lax331100Proofs.Axes

namespace Lax331100Proofs.Direct
open Finset Lax331100.Geometry Lax331100.Observations
variable {n : ℕ} {S : Sample n} {a : Axes S}

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Zone (a : Axes S) where
  A : Finset (Fin n)
  T : Finset (Fin n)
  U : Finset (Fin n)
  apart : ∀ i ∈ A, ∀ j ∈ T, a.x i < a.x j
  sub : A ⊆ U
  inc : T ⊆ U
  closed : S.ClosedUnderTriangles U
  prior : S.ClosedUnderTriangles (U \ T)

abbrev Step (n : ℕ) := Fin n × Fin n × Fin n
namespace Zone
variable (Z : Zone a) (e : Step n)
noncomputable def lo (a : Axes S) (e : Step n) := a.m e.1 e.2.1
noncomputable def hi (a : Axes S) (e : Step n) := a.m e.1 e.2.2

structure Pass : Prop where
  row : e.1 ∈ Z.A
  fst : e.2.1 ∈ Z.T
  snd : e.2.2 ∈ Z.T
  lt : lo a e < hi a e
  free : ∀ q ∈ Z.U, a.x e.1 < a.x q →
    lo a e < a.m e.1 q → a.m e.1 q < hi a e → False
  mixed : S.color e.2.1 ≠ S.color e.2.2
  clean1 : Unused S e.2.1 e.1
  clean2 : Unused S e.2.2 e.1

noncomputable def lower : Finset (Fin n) := by
  classical
  exact Z.T.filter fun j => a.m e.1 j ≤ lo a e

variable {Z} {e f g : Step n}

namespace Pass
theorem lowerLeft (h : Z.Pass e) : e.2.1 ∈ Z.lower e :=
  mem_filter.mpr ⟨h.fst,le_rfl⟩

theorem lowerRight (h : Z.Pass e) : e.2.2 ∉ Z.lower e :=
  fun k => h.lt.not_ge (mem_filter.mp k).2

theorem ne1 (h : Z.Pass e) : e.1 ≠ e.2.1 :=
  fun eq => (Z.apart _ h.row _ h.fst).ne (congrArg a.x eq)

theorem ne2 (h : Z.Pass e) : e.1 ≠ e.2.2 :=
  fun eq => (Z.apart _ h.row _ h.snd).ne (congrArg a.x eq)

theorem part (h : Z.Pass e) {j : Fin n} (hj : j ∈ Z.T) :
    j ∈ Z.lower e ↔ a.m e.1 j < hi a e := by
  constructor
  · intro m
    exact lt_of_le_of_lt (mem_filter.mp m).2 h.lt
  · intro m
    exact mem_filter.mpr ⟨hj,le_of_not_gt (fun b =>
      h.free _ (Z.inc hj) (Z.apart _ h.row _ hj) b m)⟩

theorem atStart (h : Z.Pass e) {j : Fin n} (hj : j ∈ Z.lower e) :
    a.b j (lo a e) ≤ a.b e.2.1 (lo a e) := by
  have t := (mem_filter.mp hj).1
  have v := (mem_filter.mp hj).2
  unfold lo at *
  rw [← a.meet]
  exact le_of_not_gt fun s => v.not_gt ((a.above (Z.apart _ h.row _ t)).mpr s)

theorem atEnd (h : Z.Pass e) {j : Fin n} (hj : j ∈ Z.T) (m : j ∉ Z.lower e) :
    a.b e.2.2 (hi a e) ≤ a.b j (hi a e) := by
  unfold hi
  rw [← a.meet]
  exact le_of_not_gt fun s => m ((h.part hj).mpr ((a.below (Z.apart _ h.row _ hj)).mpr s))

theorem sameTime (h : Z.Pass e) (k : Z.Pass f) (partEq : Z.lower e = Z.lower f)
    (time : lo a e = lo a f) : hi a e = hi a f ∧ e.1 = f.1 := by
  have s := h.atStart (partEq.symm ▸ k.lowerLeft : f.2.1 ∈ Z.lower e)
  have t := k.atStart (partEq ▸ h.lowerLeft : e.2.1 ∈ Z.lower f)
  rw [← time] at t
  have eq := le_antisymm t s
  have u : a.b e.1 (lo a e) = a.b f.1 (lo a e) :=
    (a.meet _ _).trans (eq.trans (by rw [time]; exact (a.meet _ _).symm))
  have p : e.1 = f.1 := by
    by_contra ne
    have m := (a.meet_iff ne).mp u
    exact (Z.apart _ k.row _ h.fst).ne (congrArg a.x (a.m_inj ne h.ne1 m))
  have ee := (k.part h.snd).not.mp (partEq ▸ h.lowerRight : e.2.2 ∉ Z.lower f)
  have ff := (h.part k.snd).not.mp (partEq.symm ▸ k.lowerRight : f.2.2 ∉ Z.lower e)
  unfold hi at *
  rw [p] at ff ⊢
  exact ⟨le_antisymm (le_of_not_gt ff) (le_of_not_gt ee),rfl⟩

theorem order (h : Z.Pass e) (k : Z.Pass f) (partEq : Z.lower e = Z.lower f)
    (early : lo a e < lo a f) : hi a e < hi a f := by
  by_contra! late
  have u : a.b f.1 (lo a f) < a.b e.1 (lo a f) := by
    have w : a.m e.1 f.2.1 ≤ lo a e := (mem_filter.mp
      (show f.2.1 ∈ Z.lower e by rw [partEq]; exact k.lowerLeft)).2
    exact lt_of_eq_of_lt (a.meet _ _) ((a.below (Z.apart _ h.row _ k.fst)).mp
      (w.trans_lt early))
  have v : a.b e.1 (hi a f) < a.b f.1 (hi a f) := by
    have w : hi a e ≤ a.m e.1 f.2.2 := le_of_not_gt
      (fun r => k.lowerRight (partEq ▸ (h.part k.snd).mpr r))
    rcases late.eq_or_lt with l | l
    · have eq : a.b f.2.2 (hi a f) = a.b f.1 (hi a f) := (a.meet _ _).symm
      have vv : a.b e.1 (hi a f) ≤ a.b f.2.2 (hi a f) :=
        le_of_not_gt (fun r => (l.le.trans w).not_gt
          ((a.below (Z.apart _ h.row _ k.snd)).mpr r))
      apply lt_of_le_of_ne (vv.trans_eq eq)
      intro he
      have ne : f.1 ≠ e.1 := by intro eg; rw [eg] at u; exact (lt_irrefl _ u)
      have mm := (a.meet_iff ne).mp he.symm
      exact (Z.apart _ h.row _ k.snd).ne (congrArg a.x (a.m_inj ne k.ne2 mm))
    · exact lt_of_lt_of_eq ((a.above (Z.apart _ h.row _ k.snd)).mp
        (l.trans_le w)) (a.meet _ _).symm
  have x : a.x f.1 < a.x e.1 := by
    rcases lt_trichotomy (a.x f.1) (a.x e.1) with l | l | l
    · exact l
    · rw [a.inj l] at u; exact False.elim (lt_irrefl _ u)
    · linarith only [a.rise l k.lt,u,v]
  exact k.free _ (Z.sub h.row) x ((a.above x).mpr u) ((a.below x).mpr v)

theorem order_le (h : Z.Pass e) (k : Z.Pass f) (partEq : Z.lower e = Z.lower f) :
    lo a e ≤ lo a f ↔ hi a e ≤ hi a f := by
  rcases lt_trichotomy (lo a e) (lo a f) with b | b | b
  · exact iff_of_true b.le (h.order k partEq b).le
  · exact iff_of_true b.le (h.sameTime k partEq b).1.le
  · exact iff_of_false b.not_ge (k.order h partEq.symm b).not_ge

theorem start_interval (h : Z.Pass e) (k : Z.Pass f) (l : Z.Pass g)
    (ef : Z.lower e = Z.lower f) (eg : Z.lower e = Z.lower g)
    (u : lo a e ≤ lo a f) (v : lo a f ≤ lo a g) (eq : e.2.1 = g.2.1) :
    e.2.1 = f.2.1 := by
  have x := h.atStart (show f.2.1 ∈ Z.lower e by rw [ef]; exact k.lowerLeft)
  have y := l.atStart (show f.2.1 ∈ Z.lower g by rw [← eg,ef]; exact k.lowerLeft)
  rw [← eq] at y
  have z := k.atStart (show e.2.1 ∈ Z.lower f by rw [← ef]; exact h.lowerLeft)
  have t := le_antisymm z (a.between u v x y)
  have m : a.b f.1 (lo a f) = a.b e.2.1 (lo a f) := (a.meet _ _).trans t.symm
  have ne : f.1 ≠ e.2.1 := fun r => (Z.apart _ k.row _ h.fst).ne (congrArg a.x r)
  exact a.m_inj ne k.ne1 ((a.meet_iff ne).mp m)

theorem end_interval (h : Z.Pass e) (k : Z.Pass f) (l : Z.Pass g)
    (ef : Z.lower e = Z.lower f) (eg : Z.lower e = Z.lower g)
    (u : hi a e ≤ hi a f) (v : hi a f ≤ hi a g) (eq : e.2.2 = g.2.2) :
    e.2.2 = f.2.2 := by
  have x := h.atEnd k.snd (by rw [ef]; exact k.lowerRight)
  have y := l.atEnd k.snd (by rw [← eg,ef]; exact k.lowerRight)
  rw [← eq] at y
  have z := k.atEnd h.snd (by rw [← ef]; exact h.lowerRight)
  have t := le_antisymm z (a.between u v x y)
  have m : a.b f.1 (hi a f) = a.b e.2.2 (hi a f) := (a.meet _ _).trans t
  have ne : f.1 ≠ e.2.2 := fun r => (Z.apart _ k.row _ h.snd).ne (congrArg a.x r)
  exact a.m_inj ne k.ne2 ((a.meet_iff ne).mp m)

end Pass
end Zone
end Lax331100Proofs.Direct
