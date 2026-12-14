import Lax331100.Observations
import Lax331100Proofs.Recovery

namespace Lax331100Proofs.Observations
open Finset Lax331100.Geometry Lax331100.Model Lax331100.Model.Base
open Lax331100.Contacts Lax331100.Observations
open Lax331100.Recovery (interior)
variable {n : ℕ} (S : Sample n) {a i j y v d : Fin n}

theorem not_arc (h : Unused S a i) : (a,i) ∉ arcs S := by
  intro u
  rcases mem_union.mp u with b | b
  · exact h.1 b
  · obtain ⟨⟨k,l⟩,hl,e⟩ := mem_image.mp b
    change (l,k) = (a,i) at e
    cases e
    exact h.2 hl

theorem blocked (ai : a ≠ i) (aj : a ≠ j) (ij : i ≠ j)
    (col : S.color a = S.color i) (eq : S.color i = S.color j) (no : Unused S a i) :
    ∃ w, interior S a i j w := by
  by_contra! h
  rcases lt_or_gt_of_ne (S.gp a i j ai ij aj.symm) with t | t
  · have u : 0 < D S i a j := by
      unfold D
      rw [flip]
      exact neg_pos.mpr t
    exact not_arc S (show Unused S i a from ⟨no.2,no.1⟩)
      (side_of_empty S u col.symm (col.trans eq)
        (fun l hl => h l (reverseInside (rotateInside hl))))
  · exact not_arc S no (side_of_empty S t col eq h)

theorem one_end (ai : a ≠ i) (aj : a ≠ j) (ij : i ≠ j)
    (col : S.color a = S.color i) (eq : S.color i = S.color j)
    (no : Unused S a i ∨ Unused S a j) : ∃ w, interior S a i j w := by
  rcases no with h | h
  · exact blocked S ai aj ij col eq h
  · obtain ⟨w,hw⟩ := blocked S aj ai ij.symm (col.trans eq) eq.symm h
    exact ⟨w,reverseInside hw⟩

noncomputable def colors (t : Fin n → Point) : Point → Bool :=
  Function.extend t S.color (fun _ => false)

theorem off_base {t : Fin n → Point} (hy : t y = P) (hv : t v = Q) (pos : 0 < (t i).2) :
    y ≠ i ∧ v ≠ i := by
  constructor
  · rintro rfl
    simp [hy,P] at pos
  · rintro rfl
    simp [hv,Q] at pos

theorem protect (h : Repeated S d y v) (k : Fin n)
    (no : Unused S y k ∧ Unused S v k) :
    Protected (univ.image (Chart.chart S v y d)) (colors S (Chart.chart S v y d))
      (Chart.chart S v y d k) := by
  let t := Chart.chart S v y d
  have inj := Chart.distinct S h.nd
  have hy : t y = P := Chart.origin S v y d
  have hv : t v = Q := Chart.first S h.nd
  intro x tx z tz who ne same
  obtain ⟨i,_,rfl⟩ := mem_image.mp tx.1
  obtain ⟨j,_,rfl⟩ := mem_image.mp tz.1
  have ii := off_base hy hv tx.2.1
  have jj := off_base hy hv tz.2.1
  have ij : i ≠ j := fun e => ne (congrArg t e)
  unfold colors at same
  rw [inj.extend_apply,inj.extend_apply] at same
  have hit : i = k ∨ j = k := who.imp (fun e => inj e) (fun e => inj e)
  have ex (a : Fin n) (ha : a = y ∨ a = v) (col : S.color a = S.color i) :
      ∃ p, (p = P ∨ p = Q) ∧ ∃ w ∈ univ.image t, Inside p (t i) (t j) w := by
    have e : (t a = P ∨ t a = Q) ∧ a ≠ i ∧ a ≠ j ∧ Unused S a k := by
      rcases ha with rfl | rfl
      · exact ⟨.inl hy,ii.1,jj.1,no.1⟩
      · exact ⟨.inr hv,ii.2,jj.2,no.2⟩
    have m : Unused S a i ∨ Unused S a j := by
      rcases hit with rfl | rfl
      · exact .inl e.2.2.2
      · exact .inr e.2.2.2
    obtain ⟨w,hw⟩ := one_end S e.2.1 e.2.2.1 ij col same m
    exact ⟨t a,e.1,t w,mem_image_of_mem _ (mem_univ w),(Chart.same_inside S h.nd _ _ _ _).mpr hw⟩
  by_cases eq : S.color y = S.color i
  · exact ex y (.inl rfl) eq
  · apply ex v (.inr rfl)
    have m := h.mixed
    revert m eq
    generalize S.color y = b
    generalize S.color v = c
    generalize S.color i = g
    cases b <;> cases c <;> cases g <;> simp

noncomputable def frame (h : Repeated S d y v) : Frame S d y v := by
  let t := Chart.chart S v y d
  have hy : t y = P := Chart.origin S v y d
  have hv : t v = Q := Chart.first S h.nd
  have hd : t d = (0,1) := Chart.last S h.nd
  have inj := Chart.distinct S h.nd
  have tip (i) (pos : 0 < (t i).2) (emp : ∀ j, ¬interior S y v i j) :
      Tip (univ.image t) (t i) := by
    refine ⟨mem_image_of_mem _ (mem_univ i),pos,?_⟩
    intro w hw hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hw
    rw [← hy,← hv] at hi
    exact emp j ((Chart.same_inside S h.nd _ _ _ _).mp hi)
  refine { pt := t
           color := colors S t
           factor := (D S y v d)⁻¹
           scale := ?_
           origin := hy
           unit := hv
           gp := ?_
           other := h.other
           ne := fun e => h.diff (inj e)
           first := tip d (by rw [hd]; exact zero_lt_one) h.empty1
           second := tip h.other h.above h.empty2
           clean := ?_ }
  · intro i j k
    unfold t
    rw [Chart.scale S h.nd,div_eq_mul_inv,mul_comm]
  · apply Audit.Base.projected_gp
    intro a ha b hb pa pb ab
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    have mi := off_base hy hv pa
    have mj := off_base hy hv pb
    have ij : i ≠ j := fun e => ab (congrArg t e)
    rw [← hy,← hv]
    unfold t
    rw [Chart.scale S h.nd,Chart.scale S h.nd]
    exact ⟨div_ne_zero (S.gp i j y ij mj.1.symm mi.1) h.nd,
      div_ne_zero (S.gp i j v ij mj.2.symm mi.2) h.nd⟩
  · intro z hz above u u' w w'
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact protect S h i (h.clean i above ⟨u,u'⟩ ⟨w,w'⟩)

/--
---
conclusion: Lax331100.Observations.to_contact
---
Normalize the base explicitly. A same-color pair of distinct tips
matches one base endpoint. An unused side forces the triangle on
that endpoint to contain a sample point. Apply the corrected support
theorem and transfer the two half-planes back to the original sample.
-/
theorem to_contact {d y v : Fin n} (h : Repeated S d y v) : Contact S d y v :=
  Audit.Frame.contact (frame S h)

end Lax331100Proofs.Observations
