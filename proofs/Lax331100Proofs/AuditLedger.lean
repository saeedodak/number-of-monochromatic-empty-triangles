import Lax331100.Costs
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

namespace Selection
open Lax331100.Model.Selection
variable {n : ℕ} (S : Selection n)

private theorem lipschitz (u : Fin n) (i : Bool) {a b : ℕ} (h : a ≤ b) :
    S.rank u i b ≤ S.rank u i a + 2 * ((b:ℤ)-a) ∧
    S.rank u i a ≤ S.rank u i b + 2 * ((b:ℤ)-a) := by
  induction b with
  | zero => have : a = 0 := by omega
            subst a
            omega
  | succ b ih =>
    by_cases h' : a ≤ b
    · have := ih h'
      have := S.step u i b
      omega
    · have : a = b+1 := by omega
      subst a
      omega

theorem mem_slots (q : ℕ) (u : Fin n) (t : ℕ) :
    (u,t) ∈ S.slots q ↔ u ∈ S.vertices q ∧ S.time q u ≤ t ∧ t < S.time q u + S.k q := by
  simp [slots]

theorem slot_count (q : ℕ) : (S.slots q).card = (S.vertices q).card * S.k q := by
  unfold slots
  rw [card_biUnion]
  · apply sum_const_nat
    intro u _
    simp
  · intro u _ v _ h
    apply disjoint_left.mpr
    rintro ⟨x,t⟩ hu hv
    simp only [mem_product, mem_singleton] at hu hv
    exact h (hu.1.symm.trans hv.1)

theorem separate {q p : ℕ} (hq : q ∈ S.nodes) (hp : p ∈ S.nodes) (hlt : q < p) :
    Disjoint (S.slots q) (S.slots p) := by
  apply disjoint_left.mpr
  rintro ⟨u,t⟩ h1 h2
  rw [mem_slots S] at h1 h2
  obtain ⟨i,hi⟩ := S.outside q hq p hp hlt u h1.1 h2.1
  have := S.inside q hq u h1.1 i
  have := S.earlier q hq p hp hlt
  rcases le_total (S.time q u) (S.time p u) with h | h
  · have := lipschitz S u i h
    omega
  · have := lipschitz S u i h
    omega

/--
---
conclusion: Lax331100.Costs.packing
---
Charge a disjoint interval to each selected vertex.
-/
theorem packing : (∑ q ∈ S.nodes, (S.vertices q).card * S.k q) ≤ 3 * n^2 := by
  have hd : (↑S.nodes : Set ℕ).PairwiseDisjoint S.slots := by
    intro q hq p hp hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact separate S hq hp h
    · exact (separate S hp hq h).symm
  have hs : S.nodes.biUnion S.slots ⊆ (univ : Finset (Fin n)) ×ˢ range (3*n) := by
    rintro ⟨u,t⟩ h
    obtain ⟨q,hq,hmem⟩ := mem_biUnion.mp h
    rw [mem_slots S] at hmem
    have := S.valid q hq u hmem.1
    have := S.size q hq
    exact mem_product.mpr ⟨mem_univ _, mem_range.mpr (by omega)⟩
  have hh := card_le_card hs
  rw [card_biUnion hd, card_product, card_range, card_univ, Fintype.card_fin] at hh
  simp only [slot_count S] at hh
  exact hh.trans (by ring_nf; exact le_rfl)
end Selection
end Lax331100Proofs.Audit
namespace Lax331100Proofs.Audit
open Finset
/-- All lines through u excluding both neighbours make the same
strict sign decision about z if the line uz separates the neighbours. -/
theorem exterior_sign {u x y z : Point} {L M : Form}
    (gp : orient u x y ≠ 0) (cut : orient u z x * orient u z y < 0)
    (lu : L.atPt u = 0) (lx : L.atPt x ≤ 0) (ly : L.atPt y ≤ 0)
    (mu : M.atPt u = 0) (mx : M.atPt x ≤ 0) (my : M.atPt y ≤ 0)
    (pos : 0 < L.atPt z) : 0 < M.atPt z := by
  have one (a b : Point) (nd : orient u a b ≠ 0) (ha : orient u z a < 0) (hb : 0 < orient u z b)
      (la : L.atPt a ≤ 0) (lb : L.atPt b ≤ 0)
      (ma : M.atPt a ≤ 0) (mb : M.atPt b ≤ 0) : 0 < M.atPt z := by
    have id (F : Form) (fu : F.atPt u = 0) :
        orient u a b * F.atPt z =
        orient u z b * F.atPt a - orient u z a * F.atPt b := by
      unfold Form.atPt at fu ⊢
      have c : F.c = -(F.a * u.1 + F.b * u.2) := by linarith
      unfold orient; rw [c]; ring
    have le : orient u a b ≤ 0 := by
      apply nonpos_of_mul_nonpos_left _ pos
      rw [id L lu]
      exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hb.le la).trans
        (mul_nonneg_of_nonpos_of_nonpos ha.le lb))
    have no_both (h1 : M.atPt a = 0) (h2 : M.atPt b = 0) (nd : orient u a b ≠ 0) :
        False := by
      unfold Form.atPt at mu h1 h2
      have hA : M.a * orient u a b = 0 := by
        unfold orient
        linear_combination (b.2-u.2)*(h1-mu) - (a.2-u.2)*(h2-mu)
      have hB : M.b * orient u a b = 0 := by
        unfold orient
        linear_combination (a.1-u.1)*(h2-mu) - (b.1-u.1)*(h1-mu)
      exact M.regular.elim (fun h => h ((mul_eq_zero.mp hA).resolve_right nd))
        (fun h => h ((mul_eq_zero.mp hB).resolve_right nd))
    have neg : orient u a b * M.atPt z < 0 := by
      rw [id M mu]
      rcases lt_or_eq_of_le ma with h | h
      · exact sub_neg.mpr ((mul_neg_of_pos_of_neg hb h).trans_le
          (mul_nonneg_of_nonpos_of_nonpos ha.le mb))
      · rw [h,mul_zero]
        exact sub_neg.mpr (mul_pos_of_neg_of_neg ha (lt_of_le_of_ne mb (fun he => no_both h he nd)))
    exact pos_of_mul_neg_right neg le
  rcases mul_neg_iff.mp cut with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact one y x (by rw [show orient u y x = -orient u x y by unfold orient; ring]; exact neg_ne_zero.mpr gp) h2 h1 ly lx my mx
  · exact one x y gp h1 h2 lx ly mx my
end Lax331100Proofs.Audit

namespace Lax331100Proofs.Audit
open Finset
variable {n : ℕ}

/--
---
conclusion: Lax331100.Costs.Mutual_supported
---
Transfer the signs of two supporting forms at a vertex.
-/
theorem Mutual.supported {S : Sample n} {u : Fin n} {T : Finset (Fin n)}
    (D : Mutual S u T) : Supported S T := by
  have neg (v) (hv : v ∈ T) :
      (D.F v).atPt (S.pt D.x) ≤ 0 ∧ (D.F v).atPt (S.pt D.y) ≤ 0 :=
    ⟨le_of_not_gt (fun h => D.empty v hv _ ⟨h,(D.neighbors v hv).1⟩),
     le_of_not_gt (fun h => D.empty v hv _ ⟨h,(D.neighbors v hv).2⟩)⟩
  intro v hv
  refine ⟨D.H v,(D.through v hv).2,?_⟩
  intro w hw
  have pos := exterior_sign D.gp (D.cut w hw)
    (D.through w hw).1 (neg w hw).1 (neg w hw).2
    (D.through v hv).1 (neg v hv).1 (neg v hv).2 (D.partner w hw)
  exact le_of_not_gt (fun h => D.empty v hv _ ⟨pos,h⟩)
end Lax331100Proofs.Audit
open Finset
namespace Lax331100Proofs.Audit
variable {n A C G E : ℕ} {S : Sample n}

namespace Ledger
variable (D : Ledger S A C G E)

def regular (q : ℕ) := (D.sel.vertices q).biUnion fun u => {u} ×ˢ D.normal q u

def lost (q : ℕ) := (D.exceptional q ∪ D.boundary q ∪ regular D q).image D.canon

def tail := D.leaves.biUnion fun q => D.left q ×ˢ D.right q

theorem regular_count (q : ℕ) (hq : q ∈ D.sel.nodes) :
    G * (regular D q).card ≤ A * ((D.sel.vertices q).card * D.sel.k q) := by
  let V := D.sel.vertices q
  calc
    _ ≤ G * ∑ u ∈ V, (({u} : Finset (Fin n)) ×ˢ D.normal q u).card :=
      Nat.mul_le_mul_left G card_biUnion_le
    _ = ∑ u ∈ V, G * (D.normal q u).card := by simp [mul_sum]
    _ ≤ ∑ _u ∈ V, A * D.sel.k q :=
      sum_le_sum (fun u hu => D.inherited q hq u hu _ (D.sub q hq u hu)
        (Mutual.supported (D.witness q hq u hu)))
    _ = _ := by rw [sum_const_nat (fun _ _ => rfl)]; unfold V; ring

theorem local_count (hc : 0 < C) (hg : C ≤ G) (q : ℕ) (hq : q ∈ D.sel.nodes) :
    C * (lost D q).card ≤ 3 * A * ((D.sel.vertices q).card * D.sel.k q) := by
  let k := D.sel.k q
  let p := (D.sel.vertices q).card
  let g := D.g q
  have gk : g * k ≤ G * p := D.groups q hq
  have cg : C * G ≤ k := D.scale q hq
  have ex : C * (D.exceptional q).card ≤ A * (p * k) := by
    calc
      _ ≤ C * (A * (k * g)) := Nat.mul_le_mul_left _ (D.fewEx q hq)
      _ = A * (C * (g * k)) := by ring
      _ ≤ A * (C * (G * p)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ gk)
      _ = A * (p * (C * G)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cg)
  have bd : C * (D.boundary q).card ≤ A * (p * k) := by
    apply Nat.le_of_mul_le_mul_left _ (hc.trans_le hg)
    calc
      _ = C * G * (D.boundary q).card := by ring
      _ ≤ A * (k^2 * g) := D.fewBd q hq
      _ = A * (k * (g * k)) := by ring
      _ ≤ A * (k * (G * p)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ gk)
      _ = _ := by ring
  have reg : C * (regular D q).card ≤ A * (p * k) :=
    (Nat.mul_le_mul_right _ hg).trans (regular_count D q hq)
  have h : (lost D q).card ≤ (D.exceptional q).card + (D.boundary q).card +
      (regular D q).card :=
    card_image_le.trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hh := Nat.mul_le_mul_left C h
  rw [Nat.mul_add,Nat.mul_add] at hh
  change _ ≤ 3 * A * (p*k)
  linarith only [hh,ex,bd,reg]

theorem total_loss (hc : 0 < C) (hg : C ≤ G) :
    C * (D.sel.nodes.biUnion (lost D)).card ≤ 9 * A * n^2 := by
  calc
    _ ≤ C * ∑ q ∈ D.sel.nodes, (lost D q).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ q ∈ D.sel.nodes, C * (lost D q).card := mul_sum _ _ _
    _ ≤ ∑ q ∈ D.sel.nodes, 3 * A * ((D.sel.vertices q).card * D.sel.k q) :=
      sum_le_sum (local_count D hc hg)
    _ ≤ 3 * A * (3 * n^2) := by
      rw [← mul_sum]; exact Nat.mul_le_mul_left _ (Selection.packing D.sel)
    _ = _ := by ring

theorem tail_count (hc : 0 < C) (hg : C * (E+1) ≤ G) :
    C * (tail D).card ≤ 4 * n^2 := by
  have h : (tail D).card ≤ D.leaves.card * E^2 := by
    calc
      _ ≤ ∑ q ∈ D.leaves, (D.left q ×ˢ D.right q).card := card_biUnion_le
      _ ≤ ∑ _q ∈ D.leaves, E^2 := by
        apply sum_le_sum
        intro q hq
        rw [card_product,pow_two]
        exact Nat.mul_le_mul (D.small q hq).1 (D.small q hq).2
      _ = _ := sum_const_nat (fun _ _ => rfl)
  have eg : E ≤ G := by nlinarith
  have ceg : C * E ≤ G := by nlinarith
  calc
    _ ≤ C * (D.leaves.card * E^2) := Nat.mul_le_mul_left _ h
    _ = (C * E) * E * D.leaves.card := by ring
    _ ≤ G * G * D.leaves.card := Nat.mul_le_mul_right _ (Nat.mul_le_mul ceg eg)
    _ ≤ 4 * n^2 := by rw [← pow_two]; exact D.fewLeaves

/--
---
conclusion: Lax331100.Costs.impossible
---
Bound both the removed pairs and the surviving pairs, then use density.
-/
theorem impossible (D : Ledger S A C G E) (hn : 0 < n)
    (hc : A * (9*A + 4) < C) (hg : C * (E+1) ≤ G) : False := by
  have cpos : 0 < C := by omega
  have cg : C ≤ G := by nlinarith
  have hcov : D.meetings.card ≤ (D.sel.nodes.biUnion (lost D)).card + (tail D).card :=
    (card_le_card D.cover).trans (card_union_le _ _)
  have h : C * n^2 ≤ A * (9*A + 4) * n^2 := by
    calc
      _ ≤ C * (A * D.meetings.card) := Nat.mul_le_mul_left _ D.density
      _ ≤ C * (A * ((D.sel.nodes.biUnion (lost D)).card + (tail D).card)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcov)
      _ = A * (C * (D.sel.nodes.biUnion (lost D)).card + C * (tail D).card) := by ring
      _ ≤ A * (9*A*n^2 + 4*n^2) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add (total_loss D cpos cg) (tail_count D cpos hg))
      _ = _ := by ring
  exact (not_le.mpr (Nat.mul_lt_mul_of_pos_right hc (by positivity : 0 < n^2))) h
end Ledger
end Lax331100Proofs.Audit
