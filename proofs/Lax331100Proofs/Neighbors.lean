import Lax331100Proofs.Passage

namespace Lax331100Proofs.Direct
open Finset Lax331100.Geometry Lax331100.Marks
variable {n : ℕ} {S : Sample n} {a : Axes S}
variable {p i j k w r z : Fin n} {U : Finset (Fin n)}

theorem inside_turn (ij : a.x p < a.x i) (ik : a.x p < a.x k)
    (pos : 0 < D S p i k) (s : 0 < D S p i w) (t : 0 < D S p w k) : a.x p < a.x w := by
  have eq : D S p i k * (a.x w - a.x p) =
      D S p i w * (a.x k - a.x p) + D S p w k * (a.x i - a.x p) := by
    simp only [a.det]
    ring
  exact sub_pos.mp (pos_of_mul_pos_right (eq.symm ▸
    add_pos (mul_pos s (sub_pos.mpr ik)) (mul_pos t (sub_pos.mpr ij)) :
    0 < D S p i k * (a.x w - a.x p)) pos.le)

theorem first_ne {i j : Fin n} (pos : 0 < D S p i j) : p ≠ i := by
  rintro rfl
  simp [D,orient] at pos

theorem last_ne {i j : Fin n} (pos : 0 < D S p i j) : p ≠ j := by
  rintro rfl
  simp [D,orient] at pos

theorem next_unique (h : Clear S U p i j) (k' : Clear S U p i k) : j = k := by
  by_contra e
  rcases turn S (last_ne h.2.1) (last_ne k'.2.1) e with u | u
  · exact k'.2.2 _ h.1 h.2.1 u
  · exact h.2.2 _ k'.1 k'.2.1 u

theorem different (h : Clear S U p i j) (reg : Regular S U p i) : S.color i ≠ S.color j := by
  rcases reg with ⟨x,r,t⟩ | ⟨⟨z,r,t⟩,_⟩
  · obtain ⟨_,hr,hi,pos,inside,unique⟩ := t
    obtain ⟨xi,ir⟩ := sector_signs S pos inside
    have hh : Clear S U p i r := by
      refine ⟨(mem_filter.mp hr).1,ir,?_⟩
      intro w hw iw wr
      have e : D S p i r * D S p x w =
          D S p x i * D S p w r + D S p x r * D S p i w := by
        unfold D orient
        ring
      have xw : 0 < D S p x w := pos_of_mul_pos_right
        (by rw [e]; exact add_pos (mul_pos xi wr) (mul_pos pos iw) :
          0 < D S p i r * D S p x w) ir.le
      have same := unique w hw xw wr
      rw [same] at iw
      simp [D,orient,mul_comm] at iw
    rw [next_unique h hh,(mem_filter.mp hi).2,(mem_filter.mp hr).2]
    cases S.color p <;> decide
  · obtain ⟨hi,_,hz,pos,inside,unique⟩ := t
    obtain ⟨iz,zr⟩ := sector_signs S pos inside
    have hh : Clear S U p i z := by
      refine ⟨(mem_filter.mp hz).1,iz,?_⟩
      intro w hw iw wz
      have same := unique w hw iw (nest S iz iw zr pos wz)
      rw [same] at wz
      simp [D,orient,mul_comm] at wz
    rw [next_unique h hh,(mem_filter.mp hi).2,(mem_filter.mp hz).2]
    cases S.color p <;> decide

structure Consecutive (a : Axes S) (U : Finset (Fin n)) (p i j : Fin n) : Prop where
  src : i ∈ U
  dst : j ∈ U
  l : a.x p < a.x i
  r : a.x p < a.x j
  lt : a.m p i < a.m p j
  gap : ∀ w ∈ U, a.x p < a.x w → a.m p i < a.m p w → a.m p w < a.m p j → False

namespace Consecutive
theorem clear (h : Consecutive a U p i j) : Clear S U p i j := by
  have pos := (a.right h.l h.r).mpr h.lt
  refine ⟨h.dst,pos,?_⟩
  intro w hw iw wj
  have x := inside_turn h.l h.r pos iw wj
  exact h.gap _ hw x ((a.right h.l x).mp iw) ((a.right x h.r).mp wj)

theorem next (h : Consecutive a U p i j) (g : Consecutive a U p i k) : j = k :=
  next_unique h.clear g.clear

theorem prev (h : Consecutive a U p i j) (g : Consecutive a U p k j) : i = k := by
  by_contra e
  rcases turn S (first_ne h.clear.2.1) (first_ne g.clear.2.1) e with u | u
  · exact h.clear.2.2 _ g.src u g.clear.2.1
  · exact g.clear.2.2 _ h.src u h.clear.2.1

theorem join (h : Consecutive a U p i j) (g : Consecutive a U p j k)
    (T : Finset (Fin n)) (i0 : i ∉ T) (k0 : k ∉ T) (tj : j ∈ T) :
    Consecutive a (U \ T) p i k := by
  refine ⟨mem_sdiff.mpr ⟨h.src,i0⟩,mem_sdiff.mpr ⟨g.dst,k0⟩,h.l,g.r,h.lt.trans g.lt,?_⟩
  intro w hw x iw wk
  obtain ⟨w1,w2⟩ := mem_sdiff.mp hw
  rcases lt_trichotomy (a.m p w) (a.m p j) with l | l | l
  · exact h.gap w w1 x iw l
  · have eq := a.m_inj (fun e => x.ne (congrArg a.x e)) (last_ne h.clear.2.1) l
    exact w2 (eq.symm ▸ tj)
  · exact g.gap w w1 x l wk

end Consecutive

def Extreme (a : Axes S) (U : Finset (Fin n)) (p j : Fin n) :=
  j ∈ U ∧ a.x p < a.x j ∧
   ((∀ w ∈ U, a.x p < a.x w → a.m p j ≤ a.m p w) ∨
    (∀ w ∈ U, a.x p < a.x w → a.m p w ≤ a.m p j))

theorem neighbors (j0 : j ∈ U) (x : a.x p < a.x j) :
    Extreme a U p j ∨ ∃ i k, Consecutive a U p i j ∧ Consecutive a U p j k := by
  classical
  by_cases q : ∀ w ∈ U, a.x p < a.x w → a.m p j ≤ a.m p w
  · exact .inl ⟨j0,x,.inl q⟩
  by_cases r : ∀ w ∈ U, a.x p < a.x w → a.m p w ≤ a.m p j
  · exact .inl ⟨j0,x,.inr r⟩
  push Not at q r
  obtain ⟨w,wu,wx,l⟩ := q
  obtain ⟨v,vu,vx,m⟩ := r
  obtain ⟨i,hi,maxi⟩ := exists_max_image
    (U.filter fun y => a.x p < a.x y ∧ a.m p y < a.m p j) (a.m p)
    ⟨w,mem_filter.mpr ⟨wu,wx,l⟩⟩
  obtain ⟨k,hk,mink⟩ := exists_min_image
    (U.filter fun y => a.x p < a.x y ∧ a.m p j < a.m p y) (a.m p)
    ⟨v,mem_filter.mpr ⟨vu,vx,m⟩⟩
  obtain ⟨iu,ix,il⟩ := mem_filter.mp hi
  obtain ⟨ku,kx,kl⟩ := mem_filter.mp hk
  exact .inr ⟨i,k,⟨iu,j0,ix,x,il,fun y yu yx iy yj =>
    iy.not_ge (maxi y (mem_filter.mpr ⟨yu,yx,yj⟩))⟩,
    ⟨j0,ku,x,kx,kl,fun y yu yx jy yk => yk.not_ge (mink y (mem_filter.mpr ⟨yu,yx,jy⟩))⟩⟩

end Lax331100Proofs.Direct
