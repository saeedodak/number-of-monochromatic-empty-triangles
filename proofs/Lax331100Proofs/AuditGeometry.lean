import Lax331100.Support
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Data.Finset.Max
import Lax331100.Model
import Lax331100Proofs.Counting

/- Adapted from TriangleAudit/QuadraticAudit.lean. Shared definitions now live
in Geometry, Hull, Contacts and Model. All remaining inputs are explicit. -/
open Lax331100.Geometry Lax331100.Hull Lax331100.Contacts Lax331100.Model
set_option autoImplicit false
namespace Lax331100Proofs.Audit
open Finset

/- Barycentric characterization of the actual strict determinant test. -/
/--
---
conclusion: Lax331100.Support.inside_iff
---
Positive barycentric coordinates characterize a strict interior point.
-/
theorem inside_iff {a b c z : Point} (nd : orient a b c ≠ 0) :
    Inside a b c z ↔ ∃ r s t : ℝ, 0 < r ∧ 0 < s ∧ 0 < t ∧
      r+s+t=1 ∧ z.1=r*a.1+s*b.1+t*c.1 ∧ z.2=r*a.2+s*b.2+t*c.2 := by
  constructor
  · intro h
    have pos : 0 < orient b c z / orient a b c ∧
        0 < orient c a z / orient a b c ∧ 0 < orient a b z / orient a b c := by
      have add : orient a b c = orient a b z + orient b c z + orient c a z := by
        unfold orient; ring
      rcases h with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
      · have hd : 0 < orient a b c := by linarith
        exact ⟨div_pos h2 hd,div_pos h3 hd,div_pos h1 hd⟩
      · have hd : orient a b c < 0 := by linarith
        exact ⟨div_pos_of_neg_of_neg h2 hd,div_pos_of_neg_of_neg h3 hd,
          div_pos_of_neg_of_neg h1 hd⟩
    refine ⟨_,_,_,pos.1,pos.2.1,pos.2.2,?_,?_,?_⟩ <;> field_simp <;> unfold orient <;> ring
  · rintro ⟨r,s,t,hr,hs,ht,eq,hx,hy⟩
    have rr : r = 1-s-t := by linarith
    have h1 : orient a b z = t * orient a b c := by
      unfold orient; rw [hx,hy,rr]; ring
    have h2 : orient b c z = r * orient a b c := by
      unfold orient; rw [hx,hy,rr]; ring
    have h3 : orient c a z = s * orient a b c := by
      unfold orient; rw [hx,hy,rr]; ring
    unfold Inside
    rw [h1,h2,h3]
    rcases lt_or_gt_of_ne nd with h | h
    · exact Or.inr ⟨mul_neg_of_pos_of_neg ht h,mul_neg_of_pos_of_neg hr h,
        mul_neg_of_pos_of_neg hs h⟩
    · exact Or.inl ⟨mul_pos ht h,mul_pos hr h,mul_pos hs h⟩

theorem nondegenerate {a b c z : Point} (h : Inside a b c z) : orient a b c ≠ 0 := by
  have add : orient a b c = orient a b z + orient b c z + orient c a z := by
    unfold orient; ring
  rcases h with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ <;> linarith

theorem side_of_inside {a b c z d f : Point} (h : Inside a b c z)
    (ha : 0 < orient d f a) (hb : 0 ≤ orient d f b) (hc : 0 ≤ orient d f c) :
    0 < orient d f z := by
  obtain ⟨r,s,t,hr,hs,ht,eq,hx,hy⟩ := (inside_iff (nondegenerate h)).mp h
  have aff : orient d f z = r * orient d f a + s * orient d f b + t * orient d f c := by
    unfold orient; rw [hx,hy,show r = 1-s-t by linarith]; ring
  rw [aff]
  exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (mul_pos hr ha)
    (mul_nonneg hs.le hb)) (mul_nonneg ht.le hc)

namespace Base
open Lax331100.Model.Base
theorem on_P {a b : Point} (ha : 0 < a.2) (hb : 0 < b.2) :
    U a < U b ↔ 0 < orient a b P := by
  rw [U,U,div_lt_div_iff₀ ha hb]
  simp only [orient,P]
  constructor <;> intro h <;> nlinarith

theorem on_Q {a b : Point} (ha : 0 < a.2) (hb : 0 < b.2) :
    V b < V a ↔ 0 < orient a b Q := by
  rw [V,V,div_lt_div_iff₀ hb ha]
  simp only [orient,Q]
  constructor <;> intro h <;> nlinarith

theorem dominates {a b : Point} (ha : 0 < a.2) (hb : 0 < b.2) :
    Inside P Q b a ↔ U a < U b ∧ V a < V b := by
  rw [on_P ha hb, on_Q hb ha]
  have h1 : orient P Q a = a.2 := by simp [orient,P,Q]
  have h2 : orient Q b a = orient b a Q := by unfold orient; ring
  have h3 : orient b P a = orient a b P := by unfold orient; ring
  unfold Inside
  rw [h1,h2,h3]
  simp [ha, not_lt.mpr ha.le, and_comm]

/--
---
conclusion: Lax331100.Support.wedge
---
The two determinant inequalities locate the interior ray.
-/
theorem wedge {p a b z : Point} (hp : p = P ∨ p = Q) (ha : 0 < a.2)
    (hb : 0 < b.2) (hu : U a < U b) (hv : V b < V a) (h : Inside p a b z) :
    0 < z.2 ∧ U z < U b ∧ V z < V a := by
  obtain ⟨r,s,t,hr,hs,ht,eq,hx,hy⟩ := (inside_iff (nondegenerate h)).mp h
  have hp0 : p.2 = 0 := by rcases hp with rfl | rfl <;> rfl
  have hp1 : 0 ≤ p.1 ∧ p.1 ≤ 1 := by rcases hp with rfl | rfl <;> simp [P,Q]
  rw [hp0, mul_zero, zero_add] at hy
  have hz : 0 < z.2 := hy.symm ▸ add_pos (mul_pos hs ha) (mul_pos ht hb)
  refine ⟨hz,?_,?_⟩
  · rw [U,U,div_lt_div_iff₀ ha hb] at hu
    rw [U,U,div_lt_div_iff₀ hz hb,hx,hy]
    linarith only [mul_lt_mul_of_pos_left hu hs, mul_nonneg (mul_nonneg hr.le hp1.1) hb.le]
  · rw [V,V,div_lt_div_iff₀ hb ha] at hv
    rw [V,V,div_lt_div_iff₀ hz ha,hx,hy]
    linarith only [mul_lt_mul_of_pos_left hv ht, mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hp1.2 hr.le) ha.le, congrArg (fun x : ℝ => x*a.2) eq]
end Base
end Lax331100Proofs.Audit
namespace Lax331100Proofs.Audit.Recovery
open Lax331100.Model.Recovery
open Finset
variable {A : Finset Point} {d e v w : Point}

theorem signs (h : Record A d v) :
    d.1 < 0 ∧ d.2 < 0 ∧ v.1 < 0 ∧ 0 < v.2 := by
  have x := h.outer
  have y := h.second
  have z := h.third
  simp only [Inside,orient,X,Y,Z] at x y z
  have dx : d.1 < 0 := by rcases x with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> linarith
  have dy : d.2 < 0 := by rcases x with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> linarith
  have vy : 0 < v.2 := by rcases y with ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> linarith
  obtain ⟨r,s,t,hr,_,_,_,hx,_⟩ := (inside_iff (nondegenerate h.third)).mp h.third
  simp [Y,Z] at hx
  exact ⟨dx,dy,by rw [hx]; exact mul_neg_of_pos_of_neg hr dx,vy⟩

private theorem excluded (a : Record A d v) (b : Record A e w)
    (hy : orient Y v w ≠ 0) (hz : 0 < orient Z v w) : False := by
  obtain ⟨dx,dy,_,_⟩ := signs a
  obtain ⟨_,_,wx,wy⟩ := signs b
  rcases lt_or_gt_of_ne hy with l | r
  · apply a.empty2 w b.mem
    right
    refine ⟨l,?_,?_⟩
    · unfold orient at hz ⊢; linarith
    · simp [orient,Y,Z,wx]
  · have yw : 0 < orient d Y w := by
      simp only [orient,Y]
      linarith only [mul_neg_of_neg_of_pos dx wy,mul_pos_of_neg_of_neg dy wx]
    obtain ⟨i,j,k,hi,hj,hk,eq,hx,hy'⟩ := (inside_iff (nondegenerate a.third)).mp a.third
    have id : i * orient v d w = j * orient Y v w + k * orient Z v w := by
      unfold orient
      rw [hx,hy',show i = 1-j-k by linarith]
      ring
    have vw : 0 < orient v d w := by
      apply pos_of_mul_pos_right _ hi.le
      rw [id]
      exact add_pos (mul_pos hj r) (mul_pos hk hz)
    exact a.empty1 w b.mem (Or.inl ⟨yw,r,vw⟩)

/--
---
conclusion: Lax331100.Support.unique
---
Use two empty triangles to exclude a second normalized candidate.
-/
theorem unique (a : Record A d v) (b : Record A e w)
    (gp : v ≠ w → orient Y v w ≠ 0 ∧ orient Z v w ≠ 0) : v = w := by
  by_contra ne
  obtain ⟨hy,hz⟩ := gp ne
  rcases lt_or_gt_of_ne hz with h | h
  · apply excluded b a
    · rw [show orient Y w v = -orient Y v w by unfold orient; ring]
      exact neg_ne_zero.mpr hy
    · unfold orient at h ⊢; linarith
  exact excluded a b hy h
end Lax331100Proofs.Audit.Recovery
namespace Lax331100Proofs.Audit.Base
open Lax331100.Model.Base
open Finset
variable (A : Finset Point)
variable {A} {a b d f : Point}

theorem upper_of_inside {z x : Point} (hx : 0 < x.2) (h : Inside P Q x z) :
    0 < z.2 := by
  obtain ⟨r,s,t,hr,hs,ht,eq,h1,h2⟩ := (inside_iff (nondegenerate h)).mp h
  simp [P,Q] at h2
  rw [h2]
  exact mul_pos ht hx

theorem lower_tip {z : Point} (hz : z ∈ A) (hz' : 0 < z.2) :
    ∃ x, Tip A x ∧ (x = z ∨ Inside P Q z x) := by
  classical
  let B := A.filter (fun x => 0 < x.2 ∧ (x = z ∨ Inside P Q z x))
  have hzB : z ∈ B := mem_filter.mpr ⟨hz,hz',Or.inl rfl⟩
  obtain ⟨x,hx,hmin⟩ := exists_min_image B U ⟨z,hzB⟩
  obtain ⟨xa,xpos,rel⟩ := mem_filter.mp hx
  refine ⟨x, ⟨xa,xpos,?_⟩,rel⟩
  intro y ya hy
  have ypos := upper_of_inside xpos hy
  have yx := (dominates ypos xpos).mp hy
  have yz : Inside P Q z y := by
    rcases rel with rfl | rel
    · exact hy
    · have xz := (dominates xpos hz').mp rel
      exact (dominates ypos hz').mpr ⟨yx.1.trans xz.1,yx.2.trans xz.2⟩
  exact (not_le.mpr yx.1) (hmin y (mem_filter.mpr ⟨ya,ypos,Or.inr yz⟩))

theorem reverse_order (gp : ProjGP A) (ha : Tip A a) (hb : Tip A b)
    (hu : U a < U b) : V b < V a := by
  have ne : a ≠ b := fun e => hu.ne (congrArg U e)
  rcases lt_or_gt_of_ne (gp a ha.1 b hb.1 ha.2.1 hb.2.1 ne).2 with h | h
  · exact False.elim (hb.2.2 a ha.1 ((dominates ha.2.1 hb.2.1).mpr ⟨hu,h⟩))
  exact h

theorem reduce_bad {z : Point} (hz : z ∈ A) (hz' : 0 < z.2)
    (hp : 0 < orient d f P) (hq : 0 < orient d f Q) (bad : 0 < orient d f z) :
    ∃ x, Tip A x ∧ 0 < orient d f x ∧ U x ≤ U z ∧ V x ≤ V z := by
  obtain ⟨x,hx,rfl | hi⟩ := lower_tip hz hz'
  · exact ⟨x,hx,bad,le_rfl,le_rfl⟩
  · have dom := (dominates hx.2.1 hz').mp hi
    exact ⟨x,hx,side_of_inside hi hp hq.le bad.le,dom.1.le,dom.2.le⟩

/-- A bad triangle witness forces a bad tip strictly between its endpoints. -/
theorem between_bad (gp : ProjGP A) (ha : Tip A a) (hb : Tip A b)
    (hab : U a < U b) (hp : 0 < orient d f P) (hq : 0 < orient d f Q)
    (sa : 0 ≤ orient d f a) (sb : 0 ≤ orient d f b)
    {p z : Point} (p0 : p = P ∨ p = Q) (hz : z ∈ A) (hi : Inside p a b z) :
    ∃ x, Tip A x ∧ 0 < orient d f x ∧ U a < U x ∧ U x < U b := by
  have h := wedge p0 ha.2.1 hb.2.1 hab (reverse_order gp ha hb hab) hi
  have sp : 0 < orient d f p := by rcases p0 with rfl | rfl <;> assumption
  obtain ⟨x,tx,bad,hU,hV⟩ := reduce_bad hz h.1 hp hq (side_of_inside hi sp sa sb)
  have va := hV.trans_lt h.2.2
  have ne : x ≠ a := fun e => va.ne (congrArg V e)
  refine ⟨x,tx,bad,?_,hU.trans_lt h.2.1⟩
  rcases lt_or_gt_of_ne (gp x tx.1 a ha.1 tx.2.1 ha.2.1 ne).1 with h | h
  · exact False.elim (ha.2.2 x tx.1 ((dominates tx.2.1 ha.2.1).mpr ⟨h,va⟩))
  exact h

theorem colors_differ {color : Point → Bool} (gp : ProjGP A)
    (ha : Tip A a) (hb : Tip A b) (h : U a < U b)
    (hp : 0 < orient d f P) (hq : 0 < orient d f Q)
    (sa : 0 ≤ orient d f a) (sb : 0 ≤ orient d f b)
    (prot : Protected A color a ∨ Protected A color b)
    (gap : ∀ x, Tip A x → 0 < orient d f x → U a < U x → U x < U b → False) :
    color a ≠ color b := by
  intro heq
  have ne : a ≠ b := fun e => h.ne (congrArg U e)
  have witness : ∃ p, (p = P ∨ p = Q) ∧ ∃ z ∈ A, Inside p a b z := by
    rcases prot with p | p
    · exact p a ha b hb (Or.inl rfl) ne heq
    · exact p a ha b hb (Or.inr rfl) ne heq
  obtain ⟨p,hp',z,hz,hi⟩ := witness
  obtain ⟨x,tx,bad,l,r⟩ := between_bad gp ha hb h hp hq sa sb hp' hz hi
  exact gap x tx bad l r

private theorem two_colors {a b c : Bool} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
    False := by cases a <;> cases b <;> cases c <;> simp_all

/--
---
conclusion: Lax331100.Support.protected_support
---
A minimal offending tip would give a monochromatic empty triangle on a protected side.
-/
theorem protected_support {color : Point → Bool} (gp : ProjGP A)
    (td : Tip A d) (tf : Tip A f) (df : U d < U f)
    (gap : ∀ x, Tip A x → U d < U x → U x < U f → False)
    (pd : Protected A color d) (pf : Protected A color f) :
    0 < orient d f P ∧ 0 < orient d f Q ∧
    ∀ z ∈ A, 0 < z.2 → orient d f z ≤ 0 := by
  classical
  have hp := (on_P td.2.1 tf.2.1).mp df
  have hq := (on_Q td.2.1 tf.2.1).mp (reverse_order gp td tf df)
  have sd : 0 ≤ orient d f d := by simp [orient]
  have sf : 0 ≤ orient d f f := by simp [orient, mul_comm]
  have neq := colors_differ gp td tf df hp hq sd sf (Or.inl pd) (fun x hx _ => gap x hx)
  refine ⟨hp,hq,?_⟩
  intro z hz hpos
  by_contra! hbad
  obtain ⟨x,tx,bx,_,_⟩ := reduce_bad hz hpos hp hq hbad
  let B := A.filter (fun y => Tip A y ∧ 0 < orient d f y)
  have hx : x ∈ B := mem_filter.mpr ⟨tx.1,tx,bx⟩
  have outer (y : Point) (ty : Tip A y) (by' : 0 < orient d f y) :
      U y < U d ∨ U f < U y := by
    have nd : y ≠ d := by rintro rfl; simp [orient] at by'
    have nf : y ≠ f := by rintro rfl; simp [orient,mul_comm] at by'
    rcases lt_or_gt_of_ne (gp y ty.1 d td.1 ty.2.1 td.2.1 nd).1 with l | l
    · exact Or.inl l
    rcases lt_or_gt_of_ne (gp y ty.1 f tf.1 ty.2.1 tf.2.1 nf).1 with r | r
    · exact False.elim (gap y ty l r)
    exact Or.inr r
  let dist := fun y => max (U d - U y) (U y - U f)
  obtain ⟨e,he,hmin⟩ := exists_min_image B dist ⟨x,hx⟩
  obtain ⟨_,te,be⟩ := mem_filter.mp he
  have avoid (y : Point) (ty : Tip A y) (by' : 0 < orient d f y)
      (l : U y < U d → U e < U y) (r : U f < U y → U y < U e) : False := by
    have hmin' := hmin y (mem_filter.mpr ⟨ty.1,ty,by'⟩)
    apply (not_lt.mpr hmin')
    unfold dist
    rcases outer y ty by' with h | h
    · apply lt_of_lt_of_le _ (le_max_left _ _)
      have := l h
      exact max_lt (by linarith) (by linarith)
    · apply lt_of_lt_of_le _ (le_max_right _ _)
      have := r h
      exact max_lt (by linarith) (by linarith)
  rcases outer e te be with h | h
  · have ed := colors_differ gp te td h hp hq be.le sd (Or.inr pd)
      (fun y ty by' l r => avoid y ty by' (fun _ => l) (fun h' => by linarith))
    have ef := colors_differ gp te tf (h.trans df) hp hq be.le sf (Or.inr pf)
      (fun y ty by' l r => avoid y ty by' (fun _ => l) (fun h' => by linarith))
    exact two_colors ed neq ef
  · have de := colors_differ gp td te (df.trans h) hp hq sd be.le (Or.inl pd)
      (fun y ty by' l r => avoid y ty by' (fun h' => by linarith) (fun _ => r))
    have fe := colors_differ gp tf te h hp hq sf be.le (Or.inl pf)
      (fun y ty by' l r => avoid y ty by' (fun h' => by linarith) (fun _ => r))
    exact two_colors neq fe de
end Lax331100Proofs.Audit.Base
namespace Lax331100Proofs.Audit.Base
open Lax331100.Model.Base
open Finset
variable {A : Finset Point} {d d' : Point}

/--
---
conclusion: Lax331100.Support.projected_gp
---
General position makes both projective coordinates injective on the upper points.
-/
theorem projected_gp (gp : ∀ a ∈ A, ∀ b ∈ A, 0 < a.2 → 0 < b.2 → a ≠ b →
    orient a b P ≠ 0 ∧ orient a b Q ≠ 0) : ProjGP A := by
  intro a ha b hb pa pb ne
  obtain ⟨p,q⟩ := gp a ha b hb pa pb ne
  have swap (z : Point) : orient b a z = - orient a b z := by unfold orient; ring
  constructor
  · rcases lt_or_gt_of_ne p with h | h
    · exact ((on_P pb pa).mpr (by rw [swap]; linarith)).ne'
    exact ((on_P pa pb).mpr h).ne
  · rcases lt_or_gt_of_ne q with h | h
    · exact ((on_Q pb pa).mpr (by rw [swap]; linarith)).ne
    exact ((on_Q pa pb).mpr h).ne'

/- The order on the two clean intervals is opposite. -/
/--
---
conclusion: Lax331100.Support.from_intervals
---
Select the next tip in the given interval and support the upper points.
-/
theorem from_intervals {color : Point → Bool} (gp : ProjGP A)
    (td : Tip A d) (td' : Tip A d') (ne : d ≠ d')
    (clean : ∀ z ∈ A, 0 < z.2 →
      min (U d) (U d') ≤ U z → U z ≤ max (U d) (U d') →
      min (V d) (V d') ≤ V z → V z ≤ max (V d) (V d') → Protected A color z) :
    ∃ f ∈ A, 0 < f.2 ∧ f ≠ d ∧ ∃ a b, ((a = d ∧ b = f) ∨ (a = f ∧ b = d)) ∧
      0 < orient a b P ∧ 0 < orient a b Q ∧
      ∀ z ∈ A, 0 < z.2 → orient a b z ≤ 0 := by
  classical
  have pd := clean d td.1 td.2.1 (min_le_left _ _) (le_max_left _ _)
    (min_le_left _ _) (le_max_left _ _)
  have ant {x y : Point} (tx : Tip A x) (ty : Tip A y) (le : U x ≤ U y) : V y ≤ V x := by
    by_cases h : x = y
    · subst y; exact le_rfl
    exact (reverse_order gp tx ty (lt_of_le_of_ne le (gp x tx.1 y ty.1 tx.2.1 ty.2.1 h).1)).le
  rcases lt_or_gt_of_ne (gp d td.1 d' td'.1 td.2.1 td'.2.1 ne).1 with l | r
  · let B := A.filter (fun y => Tip A y ∧ U d < U y)
    have h : d' ∈ B := mem_filter.mpr ⟨td'.1,td',l⟩
    obtain ⟨f,hf,sm⟩ := exists_min_image B U ⟨d',h⟩
    obtain ⟨_,tf,df⟩ := mem_filter.mp hf
    have le := sm d' h
    have pf := clean f tf.1 tf.2.1 ((min_le_left _ _).trans df.le)
      (le.trans (le_max_right _ _)) ((min_le_right _ _).trans (ant tf td' le))
      ((ant td tf df.le).trans (le_max_left _ _))
    refine ⟨f,tf.1,tf.2.1,fun e => df.ne (congrArg U e.symm),d,f,Or.inl ⟨rfl,rfl⟩,
      protected_support gp td tf df ?_ pd pf⟩
    intro x tx h1 h2
    exact (not_le.mpr h2) (sm x (mem_filter.mpr ⟨tx.1,tx,h1⟩))
  · let B := A.filter (fun y => Tip A y ∧ U y < U d)
    have h : d' ∈ B := mem_filter.mpr ⟨td'.1,td',r⟩
    obtain ⟨f,hf,sm⟩ := exists_max_image B U ⟨d',h⟩
    obtain ⟨_,tf,fd⟩ := mem_filter.mp hf
    have le := sm d' h
    have pf := clean f tf.1 tf.2.1 ((min_le_right _ _).trans le)
      (fd.le.trans (le_max_left _ _)) ((min_le_left _ _).trans (ant tf td fd.le))
      ((ant td' tf le).trans (le_max_right _ _))
    refine ⟨f,tf.1,tf.2.1,fun e => fd.ne (congrArg U e),f,d,Or.inr ⟨rfl,rfl⟩,
      protected_support gp tf td fd ?_ pf pd⟩
    intro x tx h1 h2
    exact (not_le.mpr h1) (sm x (mem_filter.mpr ⟨tx.1,tx,h2⟩))
end Lax331100Proofs.Audit.Base
namespace Lax331100Proofs.Audit
open Finset Lax331100.Model.Base Lax331100Proofs.Audit.Base
variable {n : ℕ} {S : Sample n} {d y v : Fin n}
/--
---
conclusion: Lax331100.Support.Frame_contact
---
Transfer the two strict half-plane tests through the frame.
-/
theorem Frame.contact (F : Frame S d y v) : Contact S d y v := by
  obtain ⟨f,hf,fp,_,a,b,ab,hp,hq,hout⟩ :=
    from_intervals F.gp F.first F.second F.ne F.clean
  obtain ⟨j,_,rfl⟩ := mem_image.mp hf
  have above (i) : side S y v i F.factor ↔ 0 < (F.pt i).2 := by
    unfold side
    rw [← F.scale,F.origin,F.unit]
    simp [orient,P,Q]
  have sep : ∃ t, ∀ i, side S d j i t ↔ 0 < orient a b (F.pt i) := by
    rcases ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨F.factor,fun i => by unfold side; rw [F.scale]⟩
    · refine ⟨-F.factor,fun i => ?_⟩
      unfold side
      rw [neg_mul, ← F.scale, show orient (F.pt j) (F.pt d) (F.pt i) =
        -orient (F.pt d) (F.pt j) (F.pt i) by unfold orient; ring]
  obtain ⟨t,ht⟩ := sep
  refine ⟨j,F.factor,t,(above d).mpr F.first.2.1,(above j).mpr fp,
    (ht y).mpr (by rw [F.origin]; exact hp),(ht v).mpr (by rw [F.unit]; exact hq),?_⟩
  intro i hi h
  exact (not_lt.mpr (hout _ (mem_image_of_mem F.pt (mem_univ i)) ((above i).mp hi)))
    ((ht i).mp h)
end Lax331100Proofs.Audit
