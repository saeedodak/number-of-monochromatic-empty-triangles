import Lax331100Proofs.Partition

namespace Lax331100Proofs.Sharp
open Finset Lax331100.Geometry Direct
variable {n : ℕ} {U X Y : Finset (Fin n)} {i j k : Fin n}

noncomputable def rank (U : Finset (Fin n)) (i : Fin n) :=
  index U (fun z => (z.val : ℝ)) i

theorem rlt (hi : i ∈ U) (l : i < j) : rank U i < rank U j :=
  index_lt hi (show (i.val : ℝ) < j.val by exact_mod_cast l)

theorem rle (_hi : i ∈ U) (hj : j ∈ U) (l : rank U i < rank U j) : i < j := by
  rcases lt_trichotomy i j with x | x | x
  · exact x
  · subst j; exact False.elim (lt_irrefl _ l)
  · exact False.elim (l.not_gt (rlt hj x))

theorem rinj (hi : i ∈ U) (hj : j ∈ U) (e : rank U i = rank U j) : i = j :=
  le_antisymm (le_of_not_gt fun t => e.symm.not_lt (rlt hj t))
    (le_of_not_gt fun t => e.not_lt (rlt hi t))

theorem obtain_rank {t : ℕ} (ht : t < U.card) : ∃ i ∈ U, rank U i = t := by
  have eq : U.image (rank U) = range U.card := by
    apply index_image
    intro x _ y _ h
    exact Fin.ext (by dsimp at h; exact_mod_cast h)
  exact mem_image.mp (eq.symm ▸ (mem_range.mpr ht : t ∈ range U.card))

def Frequent (U X : Finset (Fin n)) :=
  ∀ i ∈ U, ∀ j ∈ U, rank U i + 2 < rank U j → ∃ z ∈ X, i < z ∧ z < j

theorem divide (U : Finset (Fin n)) (hu : 2 ≤ U.card) :
    ∃ X Y, U = X ∪ Y ∧ Disjoint X Y ∧ 3*X.card ≤ 2*U.card ∧
      3*Y.card ≤ 2*U.card ∧ Frequent U X ∧ Frequent U Y := by
  let A (b : ℕ) := U.filter fun i => rank U i % 2 = b
  have small (b) : 3*(A b).card ≤ 2*U.card := by
    have le : (A b).card ≤ (range ((U.card+1)/2)).card := by
      apply card_le_card_of_injOn (fun i => rank U i / 2)
      · intro i hi
        have h : rank U i < U.card := index_bound _ (mem_filter.mp hi).1
        exact mem_range.mpr (by dsimp; omega)
      · intro i hi j hj h
        obtain ⟨mi,pi⟩ := mem_filter.mp hi
        obtain ⟨mj,pj⟩ := mem_filter.mp hj
        exact rinj mi mj (by dsimp only at h; omega)
    rw [card_range] at le
    omega
  have often (b) (hb : b ≤ 1) : Frequent U (A b) := by
    intro i hi j hj h
    have maxj : rank U j < U.card := index_bound _ hj
    have pick : ∃ t, rank U i < t ∧ t < rank U j ∧ t % 2 = b := by
      by_cases e : (rank U i+1)%2 = b
      · exact ⟨_,by omega,by omega,e⟩
      · exact ⟨rank U i+2,by omega,by omega,by omega⟩
    obtain ⟨t,l,r,q⟩ := pick
    obtain ⟨z,hz,rfl⟩ := obtain_rank (r.trans maxj)
    exact ⟨z,mem_filter.mpr ⟨hz,q⟩,rle hi hz l,rle hz hj r⟩
  refine ⟨A 0,A 1,?_,?_,small _,small _,often _ (by decide),often _ (by decide)⟩
  · ext i
    simp only [A,mem_union,mem_filter]
    constructor
    · intro hi
      rcases (show rank U i % 2 = 0 ∨ rank U i % 2 = 1 by omega) with l | l
      · exact .inl ⟨hi,l⟩
      · exact .inr ⟨hi,l⟩
    · exact fun h => h.elim And.left And.left
  · apply disjoint_left.mpr
    intro i hi hj
    exact Nat.zero_ne_one ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

noncomputable def short (U : Finset (Fin n)) :=
  (U ×ˢ U).filter fun e => e.1 < e.2 ∧ rank U e.2 ≤ rank U e.1 + 2

theorem short_size (U : Finset (Fin n)) : (short U).card ≤ U.card * 2 := by
  have s : (short U).card ≤ (U ×ˢ range 2).card := by
    apply card_le_card_of_injOn (fun e => (e.1,rank U e.2 - (rank U e.1 + 1)))
    · intro e he
      obtain ⟨h,l,t⟩ := mem_filter.mp he
      have m := (mem_product.mp h).1
      have := rlt m l
      exact mem_product.mpr ⟨m,mem_range.mpr (by dsimp; omega)⟩
    · rintro ⟨i,j⟩ he ⟨u,v⟩ hf eq
      change (i,j) ∈ short U at he
      change (u,v) ∈ short U at hf
      simp only [short,mem_filter,mem_product,Prod.mk.injEq] at he hf eq
      obtain ⟨rfl,e⟩ := eq
      have := rlt he.1.1 he.2.1
      have := rlt hf.1.1 hf.2.1
      exact Prod.ext rfl (show j = v from rinj he.1.2 hf.1.2 (by omega))
  rwa [card_product,card_range] at s

end Lax331100Proofs.Sharp
