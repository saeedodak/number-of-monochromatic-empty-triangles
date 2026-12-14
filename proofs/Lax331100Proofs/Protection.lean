import Lax331100.Protection
import Lax331100Proofs.AuditGeometry
import Lax331100Proofs.Fan

namespace Lax331100Proofs.Protection
open Finset Lax331100.Geometry Lax331100.Model.Base Lax331100.Protection
open Lax331100Proofs.Audit.Base

variable {A : Finset Point} {d e : Point} {color : Point → Bool}

theorem conflict (base : P ∈ A) (td : Tip A d) (old : LegacyProtected A color d) :
    color P ≠ color d := by
  intro eq
  have ne : P ≠ d := by
    rintro rfl
    have := td.2.1
    simp [P] at this
  obtain ⟨p,hp,z,hz,h⟩ := old P base d td.1 (.inr rfl) ne eq
  rcases hp with rfl | rfl
  · have := Audit.nondegenerate h
    simp [orient] at this
  · exact td.2.2 z hz (reverseInside (rotateInside h))

theorem ordered (gp : ProjGP A) (base : P ∈ A) (td : Tip A d) (te : Tip A e)
    (lt : U d < U e) (clean : ∀ z, Tip A z → U d ≤ U z → U z ≤ U e →
      V e ≤ V z → V z ≤ V d → LegacyProtected A color z) : False := by
  classical
  let B := A.filter (fun y => Tip A y ∧ U d < U y)
  have he : e ∈ B := mem_filter.mpr ⟨te.1,te,lt⟩
  obtain ⟨f,hf,sm⟩ := exists_min_image B U ⟨e,he⟩
  obtain ⟨_,tf,df⟩ := mem_filter.mp hf
  have le := sm e he
  have vf : V e ≤ V f := by
    by_cases h : f = e
    · subst f; exact le_rfl
    exact (reverse_order gp tf te (lt_of_le_of_ne le (gp f tf.1 e te.1 tf.2.1 te.2.1 h).1)).le
  have fd := reverse_order gp td tf df
  have pd := clean d td le_rfl lt.le (vf.trans fd.le) le_rfl
  have pf := clean f tf df.le le vf fd.le
  have prot : Protected A color d :=
    fun a ha b hb => pd a ha.1 b hb.1
  have hp := (on_P td.2.1 tf.2.1).mp df
  have hq := (on_Q td.2.1 tf.2.1).mp fd
  have diff := colors_differ gp td tf df hp hq (by simp [orient])
    (by simp [orient,mul_comm]) (.inl prot)
    (fun x tx _ h1 h2 => (not_le.mpr h2) (sm x (mem_filter.mpr ⟨tx.1,tx,h1⟩)))
  have a := conflict base td pd
  have b := conflict base tf pf
  revert a b diff
  generalize color P = i
  generalize color d = j
  generalize color f = k
  cases i <;> cases j <;> cases k <;> simp

/--
---
conclusion: Lax331100.Protection.legacy_impossible
---
The endpoint test forces every protected tip to differ from the
origin in color. Consecutive protected tips must differ from each
other, which is impossible for two colors under that test.
-/
theorem legacy_impossible (gp : ProjGP A) (base : P ∈ A) (td : Tip A d) (te : Tip A e)
    (ne : d ≠ e)
    (clean : ∀ z ∈ A, 0 < z.2 →
      min (U d) (U e) ≤ U z → U z ≤ max (U d) (U e) →
      min (V d) (V e) ≤ V z → V z ≤ max (V d) (V e) →
      LegacyProtected A color z) : False := by
  rcases lt_or_gt_of_ne (gp d td.1 e te.1 td.2.1 te.2.1 ne).1 with l | r
  · exact ordered gp base td te l (color := color) (fun z hz a b c g =>
      clean z hz.1 hz.2.1 ((min_le_left _ _).trans a) (b.trans (le_max_right _ _))
        ((min_le_right _ _).trans c) (g.trans (le_max_left _ _)))
  · exact ordered gp base te td r (color := color) (fun z hz a b c g =>
      clean z hz.1 hz.2.1 ((min_le_right _ _).trans a) (b.trans (le_max_left _ _))
        ((min_le_left _ _).trans c) (g.trans (le_max_right _ _)))

end Lax331100Proofs.Protection
