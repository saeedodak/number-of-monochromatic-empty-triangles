import Lax331100.Recovery
import Lax331100Proofs.AuditGeometry
import Lax331100Proofs.Fan

namespace Lax331100Proofs.Chart
open Finset Lax331100.Geometry Lax331100.Model.Recovery
open Lax331100.Recovery (interior)
variable {n : ℕ} (S : Sample n) {x y z d v w e : Fin n}

-- Coordinates in the ordered basis X-Y, Z-Y.
noncomputable def chart (x y z i : Fin n) : Point :=
  (D S y i z / D S y x z, D S y x i / D S y x z)

theorem origin (x y z : Fin n) : chart S x y z y = Y := by
  simp [chart,Y,D,orient]

theorem first (h : D S y x z ≠ 0) : chart S x y z x = X := by
  have a : D S y x x = 0 := by unfold D orient; ring
  simp [chart,X,a,h]

theorem last (h : D S y x z ≠ 0) : chart S x y z z = Z := by
  have a : D S y z z = 0 := by unfold D orient; ring
  simp [chart,Z,a,h]

set_option maxHeartbeats 800000 in
theorem scale (h : D S y x z ≠ 0) (i j k : Fin n) :
    orient (chart S x y z i) (chart S x y z j) (chart S x y z k) =
      D S i j k / D S y x z := by
  unfold chart
  rw [orient]
  dsimp only
  field_simp [h]
  unfold D orient
  ring

theorem distinct (h : D S y x z ≠ 0) : Function.Injective (chart S x y z) := by
  intro i j eq
  have same (k) : D S i j k = 0 := by
    have a := scale S h i j k
    rw [eq] at a
    have b : ∀ p q, orient p p q = 0 := by simp [orient]
    rw [b] at a
    exact (div_eq_zero_iff.mp a.symm).resolve_right h
  by_contra ne
  have hit (k) : k = i ∨ k = j := by
    by_cases ki : k = i
    · exact .inl ki
    · exact .inr (Classical.byContradiction fun kj =>
        S.gp i j k ne (Ne.symm kj) ki (same k))
  have a := hit x
  have b := hit y
  have c := hit z
  apply h
  rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> rcases c with rfl | rfl <;>
    unfold D orient <;> ring

theorem same_inside (h : D S y x z ≠ 0) (i j k l : Fin n) :
    Inside (chart S x y z i) (chart S x y z j) (chart S x y z k) (chart S x y z l) ↔
      interior S i j k l := by
  unfold interior Inside
  rw [scale S h, scale S h, scale S h]
  rcases lt_or_gt_of_ne h with a | a
  · simp only [div_lt_iff_of_neg a,lt_div_iff_of_neg a,zero_mul,D]
    tauto
  · simp only [div_lt_iff₀ a,lt_div_iff₀ a,zero_mul,D]

theorem nonzero (a : Lax331100.Recovery.Record S x y z d v) : D S y x z ≠ 0 := by
  unfold D
  rw [cyc]
  rcases a.first with ⟨_,u,_⟩ | ⟨_,u,_⟩
  · exact u.ne'
  · exact u.ne

theorem normalize (a : Lax331100.Recovery.Record S x y z d v) :
    Record (univ.image (chart S x y z)) (chart S x y z d) (chart S x y z v) := by
  have h := nonzero S a
  have one := (same_inside S h _ _ _ _).mpr a.first
  have two := (same_inside S h _ _ _ _).mpr a.second
  have three := (same_inside S h _ _ _ _).mpr a.tip
  rw [origin,first S h,last S h] at one
  rw [origin,first S h] at two
  rw [origin,last S h] at three
  refine ⟨mem_image_of_mem _ (mem_univ _),one,two,three,?_,?_⟩
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    have e := (same_inside S h d y v i).not.mpr (a.emptyLeft i)
    rw [origin] at e
    exact e
  · intro p hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    have e := (same_inside S h y v z i).not.mpr (a.emptyRight i)
    rw [origin,last S h] at e
    exact e

theorem away (a : Lax331100.Recovery.Record S x y z d v) : y ≠ v ∧ z ≠ v := by
  have h : D S y z v ≠ 0 := by
    rcases a.tip with ⟨_,j,_⟩ | ⟨_,j,_⟩
    · exact j.ne'
    · exact j.ne
  constructor <;> intro e <;> apply h <;> rw [← e] <;> unfold D orient <;> ring

theorem gp (a : Lax331100.Recovery.Record S x y z d v)
    (b : Lax331100.Recovery.Record S x y z e w) (ne : v ≠ w) :
    orient Y (chart S x y z v) (chart S x y z w) ≠ 0 ∧
    orient Z (chart S x y z v) (chart S x y z w) ≠ 0 := by
  have h := nonzero S a
  rw [← origin S x y z,← last S h,scale S h,scale S h]
  exact ⟨div_ne_zero (S.gp y v w (away S a).1 ne (away S b).1.symm) h,
    div_ne_zero (S.gp z v w (away S a).2 ne (away S b).2.symm) h⟩

/--
---
conclusion: Lax331100.Recovery.unique
---
Use the same determinant chart for both observers. Its scale can have
either sign. The normalized uniqueness lemma of the audit now applies.
-/
theorem unique {x y z d e v w : Fin n} (a : Lax331100.Recovery.Record S x y z d v)
    (b : Lax331100.Recovery.Record S x y z e w) : v = w := by
  apply distinct S (nonzero S a)
  exact Audit.Recovery.unique (normalize S a) (normalize S b) (fun ne =>
    gp S a b (fun eq => ne (congrArg (chart S x y z) eq)))

end Lax331100Proofs.Chart
