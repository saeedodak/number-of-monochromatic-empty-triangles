import Lax331100Proofs.Layers

namespace Lax331100Proofs.Sharp
open Finset Lax331100.Geometry Direct
variable {n : ℕ} {U X Y : Finset (Fin n)} {i j k : Fin n}
variable {f g y : Fin n → ℝ} {r : ℝ}

noncomputable def visible (y : Fin n → ℝ) (U : Finset (Fin n)) (r : ℝ) := by
  classical
  exact (U ×ˢ U).filter fun e => e.1 < e.2 ∧
    ∀ z ∈ U, e.1 < z → z < e.2 → r * det y e.1 e.2 z ≤ 0

theorem vis (y : Fin n → ℝ) (U : Finset (Fin n)) (r : ℝ) (i j : Fin n) :
    (i,j) ∈ visible y U r ↔ (i ∈ U ∧ j ∈ U) ∧ i < j ∧
      ∀ z ∈ U, i < z → z < j → r * det y i j z ≤ 0 := by
  classical
  simp only [visible,mem_filter,mem_product]

theorem visibility (sf : Same f y X) (u : U = X ∪ Y) (often : Frequent U X)
    (xy : Layer y X Y (-r)) (yx : Layer y Y X r)
    (sm : 3*X.card ≤ 2*U.card) (old : (visible f X r).card ≤ 6*X.card) :
    (visible y U r).card ≤ 6*U.card := by
  have sub : X ⊆ U := u.symm ▸ subset_union_left
  have bound : visible y U r ⊆ visible f X r ∪ short U := by
    rintro ⟨i,j⟩ h
    obtain ⟨⟨hi,hj⟩,ij,v⟩ := (vis _ _ _ _ _).mp h
    by_cases small : rank U j ≤ rank U i + 2
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,ij,small⟩)
    obtain ⟨z,hz,iz,zj⟩ := often i hi j hj (lt_of_not_ge small)
    have neg := v z (sub hz) iz zj
    rw [u] at hi hj
    rcases mem_union.mp hi with a | a <;> rcases mem_union.mp hj with b | b
    · apply mem_union_left
      refine (vis _ _ _ _ _).mpr ⟨⟨a,b⟩,ij,?_⟩
      intro l hl il lj
      rw [sf i a j b l hl]
      exact v l (sub hl) il lj
    · have h := xy i a z hz j b iz
      rw [show det y i z j = -det y i j z by unfold det orient; ring,neg_mul_neg] at h
      exact False.elim (neg.not_gt h)
    · have h := xy z hz j b i a zj
      rw [show det y z j i = -det y i j z by unfold det orient; ring,neg_mul_neg] at h
      exact False.elim (neg.not_gt h)
    · exact False.elim (neg.not_gt (yx i a j b z hz ij))
  have le := (card_le_card bound).trans (card_union_le _ _)
  have := short_size U
  omega

def Clear (y : Fin n → ℝ) (U : Finset (Fin n)) (i j k : Fin n) :=
  ∀ z ∈ U, ¬Inside (pt y i) (pt y j) (pt y k) (pt y z)

theorem Clear.rev (h : Clear y U i j k) : Clear y U i k j :=
  fun z hz e => h z hz (reverseInside e)

theorem Clear.rot (h : Clear y U i j k) : Clear y U j k i :=
  fun z hz e => h z hz (rotateInside (rotateInside e))

theorem Clear.base (h : Clear y U i j k) (xy : Layer y X Y r) (sub : X ⊆ U)
    (hi : i ∈ X) (hj : j ∈ X) (hk : k ∈ Y) (ij : i < j) : (i,j) ∈ visible y X r := by
  refine (vis _ _ _ _ _).mpr ⟨⟨hi,hj⟩,ij,?_⟩
  intro l hl il lj
  by_contra! p
  apply h l (sub hl)
  have q := xy l hl j hj k hk lj
  have t := xy i hi l hl k hk il
  rw [show det y l j k = det y j k l from cyc _ _ _] at q
  rw [show det y i l k = det y k i l from (cyc _ _ _).symm] at t
  rcases lt_or_ge 0 r with z | z
  · exact .inl ⟨pos_of_mul_pos_right p z.le,pos_of_mul_pos_right q z.le,pos_of_mul_pos_right t z.le⟩
  · exact .inr ⟨neg_of_mul_pos_right p z,neg_of_mul_pos_right q z,neg_of_mul_pos_right t z⟩

noncomputable def holes (y : Fin n → ℝ) (U : Finset (Fin n)) := by
  classical
  exact (U ×ˢ U ×ˢ U).filter fun e => e.1 < e.2.1 ∧ e.2.1 < e.2.2 ∧
    Clear y U e.1 e.2.1 e.2.2

theorem same_hole (h : Clear y U i j k) (sf : Same f y X) (sub : X ⊆ U)
    (hi : i ∈ X) (hj : j ∈ X) (hk : k ∈ X) (ij : i < j) (jk : j < k) :
    (i,j,k) ∈ holes f X := by
  classical
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hi,mem_product.mpr ⟨hj,hk⟩⟩,ij,jk,?_⟩
  intro z hz e
  apply h z (sub hz)
  unfold Inside at e ⊢
  unfold Same det at sf
  rwa [← sf i hi j hj z hz,← sf j hj k hk z hz,← sf k hk i hi z hz]

end Lax331100Proofs.Sharp
