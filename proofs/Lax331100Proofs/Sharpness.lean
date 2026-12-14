import Lax331100.Sharpness
import Lax331100Proofs.MixedCount

namespace Lax331100Proofs.Sharp
open Finset Lax331100.Geometry Direct
variable {n : ℕ} {U X Y : Finset (Fin n)} {i j k : Fin n}

theorem layered (m : ℕ) (size : U.card ≤ m) :
    ∃ y, GP y U ∧ (visible y U 1).card ≤ 6*U.card ∧
      (visible y U (-1)).card ≤ 6*U.card ∧ (holes y U).card ≤ 6*U.card^2 := by
  classical
  have tiny (T : Finset (Fin n)) (ht : T.card ≤ 1) :
      ∃ y, GP y T ∧ (visible y T 1).card ≤ 6*T.card ∧
        (visible y T (-1)).card ≤ 6*T.card ∧ (holes y T).card ≤ 6*T.card^2 := by
    let y : Fin n → ℝ := fun _ => 0
    have empty (r) : visible y T r = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨i,j⟩ h
      obtain ⟨⟨a,b⟩,ij,_⟩ := (vis _ _ _ _ _).mp h
      exact ij.ne (card_le_one.mp ht _ a _ b)
    have no : holes y T = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨i,j,k⟩ h
      obtain ⟨q,ij,_⟩ := mem_filter.mp h
      exact (show i < j from ij).ne (card_le_one.mp ht i (mem_product.mp q).1 j
        (mem_product.mp (mem_product.mp q).2).1)
    refine ⟨y,?_,by simp [empty],by simp [empty],by simp [no]⟩
    exact fun _ a _ b _ _ ne => False.elim (ne (card_le_one.mp ht _ a _ b))
  induction m generalizing U with
  | zero => exact tiny U (by omega)
  | succ m ih =>
    by_cases sm : U.card ≤ 1
    · exact tiny U sm
    obtain ⟨X,Y,eq,dis,sx,sy,fx,fy⟩ := divide U (by omega)
    obtain ⟨f,pf,xp,xm,xf⟩ := ih (U := X) (by omega)
    obtain ⟨g,pg,yp,ym,yg⟩ := ih (U := Y) (by omega)
    obtain ⟨y,sf,sg,xy,yx⟩ := lift_layers f g dis
    have plus := visibility sg (eq.trans (union_comm _ _)) fy yx xy sy yp
    have minus := visibility sf eq fx (by simpa only [neg_neg] using xy)
      yx sx xm
    refine ⟨y,?_,plus,minus,?_⟩
    · rw [eq]; exact join_gp sf sg pf pg xy yx
    · rw [eq]; exact hole_count sf sg dis xy yx xf yg xp ym

/--
---
conclusion: Lax331100.Sharpness.upper
---
Build two recursively interleaved layers at each step. An empty triangle
meeting both layers uses a visible pair in one of them. In either direction
there are at most six visible pairs per point, on average.
-/
theorem upper (n : ℕ) : ∃ S : Sample n, ∀ color : Fin n → Bool,
    ({ S with color := color } : Sample n).triangles.card ≤ 6*n^2 := by
  classical
  obtain ⟨y,gp,_,_,count⟩ := layered (U := (univ : Finset (Fin n))) n
    (by rw [card_univ,Fintype.card_fin])
  let S : Sample n := {
    pt := pt y
    color := fun _ => false
    distinct := by
      intro i j h
      have e : (i.val : ℝ) = j.val := congrArg Prod.fst h
      exact Fin.ext (by exact_mod_cast e)
    gp := fun i j k => gp i (mem_univ _) j (mem_univ _) k (mem_univ _) }
  refine ⟨S,?_⟩
  intro color
  rw [card_univ,Fintype.card_fin] at count
  apply le_trans _ count
  apply card_le_card
  rintro ⟨i,j,k⟩ h
  obtain ⟨_,ij,jk,_,_,empty⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨by simp,ij,jk,fun z _ => empty z⟩

end Lax331100Proofs.Sharp
