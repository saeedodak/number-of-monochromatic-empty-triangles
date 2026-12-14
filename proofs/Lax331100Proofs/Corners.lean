import Lax331100Proofs.Maximal
import Lax331100Proofs.AuditLedger

namespace Lax331100Proofs.Direct
open Finset Lax331100.Geometry Lax331100.Hull Lax331100.Contacts
variable {n : ℕ} {S : Sample n} {a : Axes S} {d : Split a}
variable {P : Finset (Fin n)} {u v x y z : Fin n}

theorem revD (S : Sample n) (i j k : Fin n) : D S i j k = -D S i k j := by
  unfold D orient
  ring

def Rim (S : Sample n) (P : Finset (Fin n)) (u x : Fin n) (s : ℝ) :=
  x ∈ P ∧ u ≠ x ∧ ∀ z ∈ P, 0 ≤ s * D S u x z

theorem extreme_ray (h : Supported S P) (hu : u ∈ P) (hp : 3 ≤ P.card)
    (s : ℝ) (hs : s ≠ 0) : ∃ x, Rim S P u x s := by
  classical
  obtain ⟨F,zf,le⟩ := h u hu
  let T := P.erase u
  let B (i : Fin n) := T.filter fun j => s * D S u i j < 0
  have ht : 2 ≤ T.card := by rw [show T = _ from rfl,card_erase_of_mem hu]; omega
  obtain ⟨i,hi,lo⟩ := exists_min_image T (fun i => (B i).card) (card_pos.mp (by omega))
  obtain ⟨ni,mi⟩ := mem_erase.mp hi
  refine ⟨i,mi,ni.symm,?_⟩
  intro j mj
  by_contra! e
  have nj : j ≠ u := by rintro rfl; simp [D,orient] at e
  have t := lo j (mem_erase.mpr ⟨nj,mj⟩)
  apply (not_lt.mpr t)
  apply card_lt_card
  constructor
  · intro l ml
    obtain ⟨vl,f⟩ := mem_filter.mp ml
    obtain ⟨nl,pl⟩ := mem_erase.mp vl
    refine mem_filter.mpr ⟨vl,?_⟩
    have il : i ≠ l := by
      rintro rfl
      rw [revD S u j i,mul_neg] at f
      linarith
    have iden : s*D S u i l * F.atPt (S.pt j) =
        s*D S u i j * F.atPt (S.pt l) + s*D S u j l * F.atPt (S.pt i) := by
      unfold Form.atPt at zf ⊢
      have c : F.c = -(F.a * (S.pt u).1 + F.b * (S.pt u).2) := by linarith
      unfold D orient
      rw [c]; ring
    have nn := add_nonneg (mul_nonneg_of_nonpos_of_nonpos e.le (le l pl))
      (mul_nonneg_of_nonpos_of_nonpos f.le (le i mi))
    rw [← iden] at nn
    have ne := mul_ne_zero hs (S.gp u i l ni.symm il nl)
    by_contra! bad
    have pos := lt_of_le_of_ne bad (Ne.symm ne)
    have ez : F.atPt (S.pt j) = 0 := le_antisymm (le j mj)
      (nonneg_of_mul_nonneg_right nn pos)
    rw [ez,mul_zero] at iden
    rcases (le i mi).lt_or_eq with li | li
    · linarith only [iden,mul_pos_of_neg_of_neg f li,
        mul_nonneg_of_nonpos_of_nonpos e.le (le l pl)]
    · rw [li,mul_zero,add_zero] at iden
      exact ne.elim (congrArg (s * ·) (line_zero F _ _ _ zf li
        ((mul_eq_zero.mp iden.symm).resolve_left e.ne)) |>.trans (mul_zero _))
  · intro sub
    have bad := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_erase.mpr ⟨nj,mj⟩,e⟩))).2
    simp [D,orient,mul_comm] at bad

structure Corner (S : Sample n) (P : Finset (Fin n)) (u x y : Fin n) : Prop where
  first : Rim S P u x 1
  last : Rim S P u y (-1)
  turn : 0 < D S u x y

theorem corner_exists (h : Supported S P) (hu : u ∈ P) (hp : 3 ≤ P.card) :
    ∃ x y, Corner S P u x y := by
  obtain ⟨x,hx⟩ := extreme_ray h hu hp 1 one_ne_zero
  obtain ⟨y,hy⟩ := extreme_ray h hu hp (-1) (by norm_num)
  refine ⟨x,y,hx,hy,?_⟩
  have xy : x ≠ y := by
    rintro rfl
    have hc : 0 < ((P.erase u).erase x).card := by
      rw [card_erase_of_mem (mem_erase.mpr ⟨hx.2.1.symm,hx.1⟩),card_erase_of_mem hu]
      omega
    obtain ⟨z,hz⟩ := card_pos.mp hc
    obtain ⟨zx,zu,mz⟩ := (show z ≠ x ∧ z ≠ u ∧ z ∈ P by simpa using hz)
    apply S.gp u x z hx.2.1 zx.symm zu
    change D S u x z = 0
    linarith [hx.2.2 z mz,hy.2.2 z mz]
  exact lt_of_le_of_ne (by simpa using hx.2.2 y hy.1) (S.gp _ _ _ hx.2.1 xy hy.2.1.symm).symm

theorem Corner.tangent (c : Corner S P u x y) (e : 0 ≤ D S u v x * D S u v y) :
    (∀ z ∈ P, 0 ≤ D S u v z) ∨ ∀ z ∈ P, D S u v z ≤ 0 := by
  have iden (z) : D S u x y * D S u v z =
      D S u v x * D S u z y + D S u v y * D S u x z := by unfold D orient; ring
  have l (z) (hz : z ∈ P) : 0 ≤ D S u x z := by simpa using c.first.2.2 z hz
  have r (z) (hz : z ∈ P) : 0 ≤ D S u z y := by
    rw [revD]; simpa using c.last.2.2 z hz
  rcases mul_nonneg_iff.mp e with ⟨a,b⟩ | ⟨a,b⟩
  · left; intro z hz
    apply nonneg_of_mul_nonneg_right _ c.turn
    rw [iden]; exact add_nonneg (mul_nonneg a (r z hz)) (mul_nonneg b (l z hz))
  · right; intro z hz
    apply nonpos_of_mul_nonpos_right _ c.turn
    rw [iden]
    exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg a (r z hz))
      (mul_nonpos_of_nonpos_of_nonneg b (l z hz))

end Lax331100Proofs.Direct
