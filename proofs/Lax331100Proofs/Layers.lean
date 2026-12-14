import Lax331100Proofs.Alternation

namespace Lax331100Proofs.Sharp
open Finset Lax331100.Geometry Direct
variable {n : ℕ} {U X Y : Finset (Fin n)} {i j k : Fin n}
variable {f g y : Fin n → ℝ} {r : ℝ}

noncomputable def pt (y : Fin n → ℝ) (i : Fin n) : Point := (i.val,y i)
noncomputable abbrev det (y : Fin n → ℝ) (i j k : Fin n) := orient (pt y i) (pt y j) (pt y k)

def Same (f y : Fin n → ℝ) (X : Finset (Fin n)) :=
  ∀ i ∈ X, ∀ j ∈ X, ∀ k ∈ X, det f i j k = det y i j k

def Layer (y : Fin n → ℝ) (X Y : Finset (Fin n)) (r : ℝ) :=
  ∀ i ∈ X, ∀ j ∈ X, ∀ k ∈ Y, i < j → 0 < r * det y i j k

-- Lift one child vertically. Only finitely many inequalities need to hold.
theorem lift_layers (f g : Fin n → ℝ) (dis : Disjoint X Y) :
    ∃ y, Same f y X ∧ Same g y Y ∧ Layer y X Y 1 ∧ Layer y Y X (-1) := by
  classical
  let base (i) := if i ∈ X then f i else g i
  let heights := (univ : Finset (Sample.Triple n)).image fun z => |det base z.1 z.2.1 z.2.2|
  obtain ⟨b,mb,top⟩ := exists_max_image (insert 0 heights) id ⟨0,mem_insert_self _ _⟩
  let t := b+1
  let y (i) := if i ∈ X then f i else g i + t
  have above (i) (hi : i ∈ Y) : y i = g i + t := if_neg (disjoint_left.mp dis · hi)
  have low (i) (hi : i ∈ X) : y i = f i := if_pos hi
  have bg (i) (hi : i ∈ Y) : base i = g i := if_neg (disjoint_left.mp dis · hi)
  have bf (i) (hi : i ∈ X) : base i = f i := if_pos hi
  have large (i j k : Fin n) (ij : i < j) : |det base i j k| < (j.val - (i.val : ℝ))*t := by
    have nonneg : 0 ≤ b := top 0 (mem_insert_self _ _)
    have h : |det base i j k| ≤ b := top _ (mem_insert_of_mem (mem_image.mpr
      ⟨(i,j,k),mem_univ _,rfl⟩))
    have gap : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from ij)
    have one : 1 ≤ (j.val : ℝ) - i.val := by linarith
    have tp : 0 < t := by unfold t; linarith
    exact lt_of_lt_of_le (show |det base i j k| < t by unfold t; linarith)
      (by simpa using mul_le_mul_of_nonneg_right one tp.le)
  refine ⟨y,?_,?_,?_,?_⟩
  · intro i hi j hj k hk
    simp [det,pt,low i hi,low j hj,low k hk]
  · intro i hi j hj k hk
    simp only [det,orient,pt,above i hi,above j hj,above k hk]
    ring
  · intro i hi j hj k hk ij
    have eq : det y i j k = det base i j k + (j.val - (i.val : ℝ))*t := by
      simp only [det,orient,pt,low i hi,low j hj,above k hk,bf i hi,bf j hj,bg k hk]; ring
    rw [eq]
    linarith [(abs_lt.mp (large i j k ij)).1]
  · intro i hi j hj k hk ij
    have eq : det y i j k = det base i j k - (j.val - (i.val : ℝ))*t := by
      simp only [det,orient,pt,above i hi,above j hj,low k hk,bg i hi,bg j hj,bf k hk]; ring
    rw [eq]
    linarith [(abs_lt.mp (large i j k ij)).2]

def GP (y : Fin n → ℝ) (X : Finset (Fin n)) :=
  ∀ i ∈ X, ∀ j ∈ X, ∀ k ∈ X, i ≠ j → j ≠ k → k ≠ i → det y i j k ≠ 0

theorem Layer.ne (h : Layer y X Y r) (hi : i ∈ X) (hj : j ∈ X) (hk : k ∈ Y)
    (ij : i ≠ j) : det y i j k ≠ 0 := by
  intro e
  rcases ij.lt_or_gt with l | l
  · have := h i hi j hj k hk l
    simp [e] at this
  · have := h j hj i hi k hk l
    rw [show det y j i k = -det y i j k from flip _ _ _,e] at this
    simp at this

theorem join_gp (sf : Same f y X) (sg : Same g y Y) (pf : GP f X) (pg : GP g Y)
    (xy : Layer y X Y 1) (yx : Layer y Y X (-1)) : GP y (X ∪ Y) := by
  intro i hi j hj k hk ij jk ki
  have l : det y i j k = det y j k i := cyc _ _ _
  have m : det y i j k = det y k i j := (cyc _ _ _).symm
  rcases mem_union.mp hi with a | a <;> rcases mem_union.mp hj with b | b <;>
    rcases mem_union.mp hk with c | c
  · rw [← sf i a j b k c]; exact pf i a j b k c ij jk ki
  · exact xy.ne a b c ij
  · rw [m]; exact xy.ne c a b ki
  · rw [l]; exact yx.ne b c a jk
  · rw [l]; exact xy.ne b c a jk
  · rw [m]; exact yx.ne c a b ki
  · exact yx.ne a b c ij
  · rw [← sg i a j b k c]; exact pg i a j b k c ij jk ki

end Lax331100Proofs.Sharp
