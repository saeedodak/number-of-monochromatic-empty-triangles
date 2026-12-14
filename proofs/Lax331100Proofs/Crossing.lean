import Lax331100Proofs.Corners

namespace Lax331100Proofs.Direct
open Finset Lax331100.Geometry Lax331100.Hull Lax331100.Contacts
variable {n : ℕ} {S : Sample n} {a : Axes S} {d : Split a}
variable {P : Finset (Fin n)} {i j k l v : Fin n} {s : ℝ}

theorem one_exit (hi : i ∈ P) (hk : k ∈ P) (ij : Rim S P i j s) (kl : Rim S P k l s)
    (sn : s ≠ 0) (v w : Fin n) (r : ℝ)
    (pi : 0 < r * D S v w i) (nj : r * D S v w j ≤ 0)
    (pk : 0 < r * D S v w k) (nl : r * D S v w l ≤ 0) : i = k := by
  by_contra ik
  have a1 : 0 ≤ s * D S j k l := by
    rw [show D S j k l = D S k l j from cyc _ _ _]
    exact kl.2.2 _ ij.1
  have a2 : 0 ≤ s * D S i k l := by
    rw [show D S i k l = D S k l i from cyc _ _ _]
    exact kl.2.2 _ hi
  have a3 := ij.2.2 _ kl.1
  have a4 := ij.2.2 _ hk
  by_cases jl : j = l
  · subst l
    rw [show D S i k j = -D S i j k from revD _ _ _ _,mul_neg] at a2
    exact mul_ne_zero sn (S.gp i j k ij.2.1 kl.2.1.symm (Ne.symm ik))
      (show s * D S i j k = 0 by linarith)
  have jk : j ≠ k := fun e => (not_lt.mpr nj) (e.symm ▸ pk)
  have pos := lt_of_le_of_ne a1 (Ne.symm (mul_ne_zero sn (S.gp j k l jk kl.2.1 (Ne.symm jl))))
  have eq : r*D S v w i*(s*D S j k l) - r*D S v w j*(s*D S i k l) +
      r*D S v w k*(s*D S i j l) - r*D S v w l*(s*D S i j k) = 0 := by
    unfold D orient
    ring
  linarith only [eq,mul_pos pi pos,mul_nonpos_of_nonpos_of_nonneg nj a2,
    mul_nonneg pk.le a3,mul_nonpos_of_nonpos_of_nonneg nl a4]

def Apart (a : Axes S) (v : Fin n) (P : Finset (Fin n)) :=
  (∀ i ∈ P, a.x v < a.x i) ∨ ∀ i ∈ P, a.x i < a.x v

theorem Apart.ne (h : Apart a v P) (hi : i ∈ P) : v ≠ i := by
  rintro rfl
  rcases h with h | h <;> exact lt_irrefl _ (h _ hi)

theorem Apart.cmp (h : Apart a v P) (hi : i ∈ P) (hj : j ∈ P) :
    a.idx v i < a.idx v j ↔ 0 < D S v i j := by
  rw [a.idx_order (h.ne hi) (h.ne hj)]
  rcases h with h | h
  · exact (a.right (h i hi) (h j hj)).symm
  · exact (a.left (h i hi) (h j hj)).symm

-- A cut in a slope list has at most two exits in either direction.
def Leaves (S : Sample n) (P : Finset (Fin n)) (I : Fin n → Prop) (i : Fin n) :=
  I i ∧ ∃ j s, Rim S P i j s ∧ (s = 1 ∨ s = -1) ∧ ¬ I j

noncomputable def exits (S : Sample n) (P : Finset (Fin n)) (I : Fin n → Prop) := by
  classical
  exact P.filter (Leaves S P I)

theorem exit_count (h : Apart a v P) (I : Fin n → Prop)
    (sep : (∀ i ∈ P, ∀ j ∈ P, I i → ¬ I j → a.idx v i < a.idx v j) ∨
      (∀ i ∈ P, ∀ j ∈ P, I i → ¬ I j → a.idx v j < a.idx v i)) :
    (exits S P I).card ≤ 2 := by
  classical
  let T (s : ℝ) := P.filter fun i => I i ∧ ∃ j, Rim S P i j s ∧ ¬ I j
  have small (s : ℝ) (sn : s ≠ 0) : (T s).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi k hk
    obtain ⟨mi,pi,j,ij,nj⟩ := mem_filter.mp hi
    obtain ⟨mk,pk,l,kl,nl⟩ := mem_filter.mp hk
    have find : ∃ w ∈ P, ¬ I w ∧ ∃ r : ℝ,
        (∀ z ∈ P, I z → 0 < r * D S v w z) ∧
        r * D S v w j ≤ 0 ∧ r * D S v w l ≤ 0 := by
      let U := P.filter fun z => ¬ I z
      have mj : j ∈ U := mem_filter.mpr ⟨ij.1,nj⟩
      have ml : l ∈ U := mem_filter.mpr ⟨kl.1,nl⟩
      rcases sep with left | right
      · obtain ⟨w,mw,lo⟩ := exists_min_image U (a.idx v) ⟨j,mj⟩
        obtain ⟨pw,nw⟩ := mem_filter.mp mw
        have no (z) (mz : z ∈ U) : -1 * D S v w z ≤ 0 := by
          have b := mt (h.cmp (mem_filter.mp mz).1 pw).mpr (lo z mz).not_gt
          rw [revD]
          linarith
        refine ⟨w,pw,nw,-1,?_,no j mj,no l ml⟩
        intro z mz pz
        rw [revD]
        linarith [(h.cmp mz pw).mp (left z mz w pw pz nw)]
      · obtain ⟨w,mw,up⟩ := exists_max_image U (a.idx v) ⟨j,mj⟩
        obtain ⟨pw,nw⟩ := mem_filter.mp mw
        have no (z) (mz : z ∈ U) : 1 * D S v w z ≤ 0 := by
          rw [one_mul]
          exact le_of_not_gt (mt (h.cmp pw (mem_filter.mp mz).1).mpr (up z mz).not_gt)
        refine ⟨w,pw,nw,1,?_,no j mj,no l ml⟩
        intro z mz pz
        rw [one_mul]
        exact (h.cmp pw mz).mp (right z mz w pw pz nw)
    obtain ⟨w,_,_,r,pos,x,y⟩ := find
    exact one_exit mi mk ij kl sn v w r (pos i mi pi) x (pos k mk pk) y
  have sub : exits S P I ⊆ T 1 ∪ T (-1) := by
    intro i hi
    obtain ⟨mi,pi,j,s,ij,e,nj⟩ := mem_filter.mp hi
    rcases e with rfl | rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨mi,pi,j,ij,nj⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mi,pi,j,ij,nj⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (small 1 one_ne_zero) (small (-1) (by norm_num))))

end Lax331100Proofs.Direct
