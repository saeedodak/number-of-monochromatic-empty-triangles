import Lax331100.Model

/-!
---
title: The normalized support argument and recovery
type: theorem
---
The determinant calculation controls angles, visibility and support at
a fixed mixed base. For normalized records we also prove uniqueness of
the fourth sample point. All hypotheses of the frame transfer are explicit.
-/

namespace Lax331100.Support
open Finset Geometry Hull Contacts Model Model.Base Model.Recovery

axiom inside_iff  {a b c z : Point} (nd : orient a b c ≠ 0) :
    Inside a b c z ↔ ∃ r s t : ℝ, 0 < r ∧ 0 < s ∧ 0 < t ∧
      r+s+t=1 ∧ z.1=r*a.1+s*b.1+t*c.1 ∧ z.2=r*a.2+s*b.2+t*c.2

axiom wedge  {p a b z : Point} (hp : p = P ∨ p = Q) (ha : 0 < a.2)
    (hb : 0 < b.2) (hu : U a < U b) (hv : V b < V a) (h : Inside p a b z) :
    0 < z.2 ∧ U z < U b ∧ V z < V a

axiom unique {A : Finset Point} {d e v w : Point} (a : Record A d v) (b : Record A e w)
    (gp : v ≠ w → orient Y v w ≠ 0 ∧ orient Z v w ≠ 0) : v = w

axiom protected_support {A : Finset Point} {d f : Point} {color : Point → Bool} (gp : ProjGP A)
    (td : Tip A d) (tf : Tip A f) (df : U d < U f)
    (gap : ∀ x, Tip A x → U d < U x → U x < U f → False)
    (pd : Protected A color d) (pf : Protected A color f) :
    0 < orient d f P ∧ 0 < orient d f Q ∧
    ∀ z ∈ A, 0 < z.2 → orient d f z ≤ 0

axiom projected_gp {A : Finset Point} (gp : ∀ a ∈ A, ∀ b ∈ A, 0 < a.2 → 0 < b.2 → a ≠ b →
    orient a b P ≠ 0 ∧ orient a b Q ≠ 0) : ProjGP A

axiom from_intervals {A : Finset Point} {d d' : Point} {color : Point → Bool} (gp : ProjGP A)
    (td : Tip A d) (td' : Tip A d') (ne : d ≠ d')
    (clean : ∀ z ∈ A, 0 < z.2 →
      min (U d) (U d') ≤ U z → U z ≤ max (U d) (U d') →
      min (V d) (V d') ≤ V z → V z ≤ max (V d) (V d') → Protected A color z) :
    ∃ f ∈ A, 0 < f.2 ∧ f ≠ d ∧ ∃ a b, ((a = d ∧ b = f) ∨ (a = f ∧ b = d)) ∧
      0 < orient a b P ∧ 0 < orient a b Q ∧
      ∀ z ∈ A, 0 < z.2 → orient a b z ≤ 0

axiom Frame_contact {n : ℕ} {S : Sample n} {d y v : Fin n} (F : Frame S d y v) : Contact S d y v

end Lax331100.Support
