import Lax331100Proofs.FiniteRamsey

namespace Lax331100Proofs.Direct
open Finset Lax331100.Geometry Lax331100.Hull Lax331100.Contacts
variable {n : ℕ} {S : Sample n} {a : Axes S} {d : Split a}
namespace Ramsey
variable {U : Finset (Fin n)}

theorem successor (big : 2 ≤ U.card) (i : Fin n) (hi : i ∈ U) :
    ∃ j ∈ U, i ≠ j ∧ ∀ z ∈ U, i ≠ z → j ≠ z →
      (i < j ∧ j < z) ∨ (j < z ∧ z < i) ∨ (z < i ∧ i < j) := by
  by_cases e : (U.filter (i < ·)).Nonempty
  · let j := (U.filter (i < ·)).min' e
    obtain ⟨mj,lt⟩ := mem_filter.mp (show j ∈ U.filter (i < ·) from min'_mem _ _)
    refine ⟨j,mj,lt.ne,?_⟩
    intro z hz iz jz
    rcases iz.lt_or_gt with l | l
    · exact .inl ⟨lt,lt_of_le_of_ne (min'_le _ z (mem_filter.mpr ⟨hz,l⟩)) jz⟩
    · exact .inr (.inr ⟨l,lt⟩)
  · let j := U.min' ⟨i,hi⟩
    have top (z) (hz : z ∈ U) : z ≤ i := le_of_not_gt (fun l =>
      e ⟨z,mem_filter.mpr ⟨hz,l⟩⟩)
    have ne : i ≠ j := by
      intro eq
      have sub (z) (hz : z ∈ U) : z = i :=
        le_antisymm (top z hz) (eq ▸ (show j ≤ z from min'_le U z hz))
      have sm : U.card ≤ 1 := card_le_one.mpr (fun z hz w hw => (sub z hz).trans (sub w hw).symm)
      omega
    exact ⟨j,min'_mem _ _,ne,fun z hz iz jz => .inr (.inl
      ⟨lt_of_le_of_ne (min'_le U z hz) jz,lt_of_le_of_ne (top z hz) iz.symm⟩)⟩

theorem support_line (S : Sample n) (i j : Fin n) (ij : i ≠ j) (r : ℝ) (rn : r ≠ 0) :
    ∃ F : Form, ∀ z, F.atPt (S.pt z) = r*D S i j z := by
  let A := -r*((S.pt j).2-(S.pt i).2)
  let B := r*((S.pt j).1-(S.pt i).1)
  have reg : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! h
    exact ij (S.distinct (Prod.ext (sub_eq_zero.mp
      ((mul_eq_zero.mp h.2).resolve_left rn)).symm (sub_eq_zero.mp
        ((mul_eq_zero.mp h.1).resolve_left (neg_ne_zero.mpr rn))).symm))
  refine ⟨⟨A,B,-(A*(S.pt i).1 + B*(S.pt i).2),reg⟩,?_⟩
  intro z
  simp only [Form.atPt,A,B,D,orient]
  ring

theorem from_triples (S : Sample n) (big : 2 ≤ U.card) (r : ℝ) (rn : r ≠ 0)
    (same : ∀ i ∈ U, ∀ j ∈ U, ∀ z ∈ U, i < j → j < z → r*D S i j z ≤ 0) :
    Supported S U := by
  intro i hi
  obtain ⟨j,hj,ij,c⟩ := successor big i hi
  obtain ⟨F,e⟩ := support_line S i j ij r rn
  refine ⟨F,by rw [e]; simp [D,orient],?_⟩
  intro z hz
  rw [e]
  by_cases iz : i = z
  · subst z; simp [D,orient]
  by_cases jz : j = z
  · subst z; simp [D,orient,mul_comm]
  rcases c z hz iz jz with ⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y⟩
  · exact same i hi j hj z hz x y
  · rw [show D S i j z = D S j z i from cyc _ _ _]
    exact same j hj z hz i hi x y
  · rw [show D S i j z = D S z i j from (cyc _ _ _).symm]
    exact same z hz i hi j hj x y

theorem convex_subset (m : ℕ) (hm : 2 ≤ m) :
    ∃ E : ℕ, ∀ n : ℕ, ∀ S : Sample n, ∀ U : Finset (Fin n), E ≤ U.card →
      ∃ T ⊆ U, Supported S T ∧ m ≤ T.card := by
  classical
  refine ⟨tripleN m,?_⟩
  intro n S U large
  obtain ⟨c,T,sub,sz,h⟩ := triples m U large (fun i j k => decide (0 < D S i j k))
  refine ⟨T,sub,?_,sz⟩
  cases c with
  | true =>
    apply from_triples S (hm.trans sz) (-1) (by norm_num)
    intro i hi j hj z hz x y
    have l : 0 < D S i j z := of_decide_eq_true (h i hi j hj z hz x y)
    linarith
  | false =>
    apply from_triples S (hm.trans sz) 1 one_ne_zero
    intro i hi j hj z hz x y
    rw [one_mul]
    exact le_of_not_gt (of_decide_eq_false (h i hi j hj z hz x y))

end Ramsey
end Lax331100Proofs.Direct
