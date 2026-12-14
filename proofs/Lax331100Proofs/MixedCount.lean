import Lax331100Proofs.Visible

namespace Lax331100Proofs.Sharp
open Finset Lax331100.Geometry Direct
variable {n : ℕ} {U X Y : Finset (Fin n)} {i j k : Fin n}
variable {f g y : Fin n → ℝ} {r : ℝ}

-- A visible pair is already sorted. Insert the third vertex once.
def insertVertex (t : Edge n × Fin n) : Sample.Triple n :=
  if t.2 < t.1.1 then (t.2,t.1.1,t.1.2)
  else if t.2 < t.1.2 then (t.1.1,t.2,t.1.2)
  else (t.1.1,t.1.2,t.2)

def variants (V : Finset (Edge n)) (Y : Finset (Fin n)) :=
  (V ×ˢ Y).image insertVertex

theorem variants_size (V : Finset (Edge n)) (Y : Finset (Fin n)) :
    (variants V Y).card ≤ V.card*Y.card := by
  rw [← card_product]
  exact card_image_le

theorem mixed (h : Clear y U i j k) (xy : Layer y X Y r) (sub : X ⊆ U)
    (ij : i < j) (jk : j < k)
    (m : (i ∈ X ∧ j ∈ X ∧ k ∈ Y) ∨ (i ∈ X ∧ j ∈ Y ∧ k ∈ X) ∨
      (i ∈ Y ∧ j ∈ X ∧ k ∈ X)) : (i,j,k) ∈ variants (visible y X r) Y := by
  apply mem_image.mpr
  rcases m with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c⟩
  · exact ⟨((i,j),k),mem_product.mpr ⟨h.base xy sub a b c ij,c⟩,
      by simp [insertVertex,(ij.trans jk).not_gt,jk.not_gt]⟩
  · exact ⟨((i,k),j),mem_product.mpr ⟨h.rev.base xy sub a c b (ij.trans jk),b⟩,
      by simp [insertVertex,ij.not_gt,jk]⟩
  · exact ⟨((j,k),i),mem_product.mpr ⟨h.rot.base xy sub b c a jk,a⟩,
      by simp [insertVertex,ij]⟩

theorem same_vis (sf : Same f y X) (r : ℝ) : (visible y X r).card ≤ (visible f X r).card := by
  apply card_le_card
  rintro ⟨i,j⟩ h
  obtain ⟨⟨a,b⟩,ij,v⟩ := (vis _ _ _ _ _).mp h
  refine (vis _ _ _ _ _).mpr ⟨⟨a,b⟩,ij,?_⟩
  intro z hz l t
  rw [sf i a j b z hz]
  exact v z hz l t

theorem hole_count (sf : Same f y X) (sg : Same g y Y) (dis : Disjoint X Y)
    (xy : Layer y X Y 1) (yx : Layer y Y X (-1))
    (xf : (holes f X).card ≤ 6*X.card^2) (yg : (holes g Y).card ≤ 6*Y.card^2)
    (vx : (visible f X 1).card ≤ 6*X.card) (vy : (visible g Y (-1)).card ≤ 6*Y.card) :
    (holes y (X ∪ Y)).card ≤ 6*(X ∪ Y).card^2 := by
  classical
  let L := variants (visible y X 1) Y
  let R := variants (visible y Y (-1)) X
  have sub : holes y (X ∪ Y) ⊆ holes f X ∪ holes g Y ∪ (L ∪ R) := by
    rintro ⟨i,j,k⟩ h
    obtain ⟨m,ij,jk,c⟩ := mem_filter.mp h
    change Clear y (X ∪ Y) i j k at c
    obtain ⟨hi,hj,hk⟩ := (show i ∈ X ∪ Y ∧ j ∈ X ∪ Y ∧ k ∈ X ∪ Y from
      ⟨(mem_product.mp m).1,mem_product.mp (mem_product.mp m).2⟩)
    have l := mixed c xy subset_union_left ij jk
    have r := mixed c yx subset_union_right ij jk
    rcases mem_union.mp hi with a | a <;> rcases mem_union.mp hj with b | b <;>
      rcases mem_union.mp hk with d | d
    · exact mem_union_left _ (mem_union_left _ (same_hole c sf subset_union_left a b d ij jk))
    · exact mem_union_right _ (mem_union_left _ (l (.inl ⟨a,b,d⟩)))
    · exact mem_union_right _ (mem_union_left _ (l (.inr (.inl ⟨a,b,d⟩))))
    · exact mem_union_right _ (mem_union_right _ (r (.inr (.inr ⟨a,b,d⟩))))
    · exact mem_union_right _ (mem_union_left _ (l (.inr (.inr ⟨a,b,d⟩))))
    · exact mem_union_right _ (mem_union_right _ (r (.inr (.inl ⟨a,b,d⟩))))
    · exact mem_union_right _ (mem_union_right _ (r (.inl ⟨a,b,d⟩)))
    · exact mem_union_left _ (mem_union_right _ (same_hole c sg subset_union_right a b d ij jk))
  have l : L.card ≤ 6*X.card*Y.card := (variants_size _ _).trans
    (Nat.mul_le_mul_right _ ((same_vis sf _).trans vx))
  have r : R.card ≤ 6*Y.card*X.card := (variants_size _ _).trans
    (Nat.mul_le_mul_right _ ((same_vis sg _).trans vy))
  apply ((card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add xf yg))
    ((card_union_le _ _).trans (Nat.add_le_add l r))))).trans_eq
  rw [card_union_of_disjoint dis]
  ring

end Lax331100Proofs.Sharp
