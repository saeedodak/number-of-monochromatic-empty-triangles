import Lax331100.AuditReduction
import Lax331100Proofs.AuditGeometry
import Lax331100Proofs.AuditLedger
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
variable {n : ℕ} {B : Finset (Pair n)}
namespace Coding
variable (D : Coding B)
theorem disjoint_codes : (↑B : Set (Pair n)).PairwiseDisjoint D.codes := by
  intro b hb e he ne
  apply disjoint_left.mpr
  intro c hc hc'
  obtain ⟨_,h1⟩ := D.record b hb c hc
  obtain ⟨_,h2⟩ := D.record e he c hc'
  apply ne
  apply Prod.ext ((D.y b hb c hc).trans (D.y e he c hc').symm)
  exact D.one c (Recovery.unique h1 h2 (fun h => D.gp b hb e he c hc hc'
    (fun eq => h (congrArg (D.chart c) eq))))

def space (q : ℕ) : Finset (Code n) :=
  {q} ×ˢ D.labels q ×ˢ D.labels q ×ˢ D.labels q

theorem count : B.card * D.m ≤ ∑ q ∈ D.cells, (D.labels q).card ^ 3 := by
  have sub : B.biUnion D.codes ⊆ D.cells.biUnion (space D) := by
    intro c hc
    obtain ⟨b,hb,hc'⟩ := mem_biUnion.mp hc
    obtain ⟨h0,h1,h2,h3⟩ := D.fit b hb c hc'
    exact mem_biUnion.mpr ⟨c.1,h0,mem_product.mpr ⟨mem_singleton.mpr rfl,
      mem_product.mpr ⟨h1,mem_product.mpr ⟨h2,h3⟩⟩⟩⟩
  calc
    _ = ∑ _b ∈ B, D.m := (sum_const_nat (fun _ _ => rfl)).symm
    _ ≤ ∑ b ∈ B, (D.codes b).card := sum_le_sum D.rich
    _ = (B.biUnion D.codes).card := (card_biUnion (disjoint_codes D)).symm
    _ ≤ (D.cells.biUnion (space D)).card := card_le_card sub
    _ ≤ ∑ q ∈ D.cells, (space D q).card := card_biUnion_le
    _ = _ := by
      apply sum_congr rfl
      intro q _
      simp [space,card_product]
      ring

/--
---
conclusion: Lax331100.AuditReduction.sparse
---
Use disjoint code sets, the richness bound, and the budget.
-/
theorem sparse (H : ℕ)
    (budget : H * (∑ q ∈ D.cells, (D.labels q).card ^ 3) ≤ n^2 * D.m) :
    H * B.card ≤ n^2 := by
  apply Nat.le_of_mul_le_mul_right _ D.pos
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left H (count D)).trans budget
end Coding
end Lax331100Proofs.Audit
namespace Lax331100Proofs.Audit
open Finset Lax331100.Model.Base Lax331100Proofs.Audit.Base
variable {n : ℕ} {S : Sample n} {d y v : Fin n}
theorem sides_conditional (extract : Extraction) (process : Processing) : ManySides := by
  obtain ⟨R,hR,ext⟩ := extract
  obtain ⟨A,_,pr⟩ := process R hR
  let C := A * (9*A + 4) + 4
  have c4 : 4 ≤ C := by unfold C; omega
  obtain ⟨E,pr'⟩ := pr C c4
  let G := C * (E+1)
  have cg : C ≤ G := by unfold G; nlinarith
  obtain ⟨H,N,hH,proc⟩ := pr' G cg
  obtain ⟨M,N',hM,get⟩ := ext H hH
  refine ⟨M,max 1 (max N N'),hM,?_⟩
  intro n hn S
  by_contra! h
  obtain ⟨S',D,K,budget,fr⟩ := get n (by omega) S h
  have net : ∀ p ∈ D.pairs, ∃ v, (p.2,v) ∈ D.bases ∧ Contact S' p.1 p.2 v := by
    intro p hp
    obtain ⟨v,hv,⟨F⟩⟩ := fr p hp
    exact ⟨v,hv,Frame.contact F⟩
  obtain ⟨L⟩ := proc n (by omega) S' D (Coding.sparse K H budget) net
  exact Ledger.impossible L (by omega) (by unfold C; omega) (le_refl G)


/--
---
conclusion: Lax331100.AuditReduction.quadratic_conditional
---
Choose the parameters in order and apply the counting contradiction.
-/
theorem quadratic_conditional (extract : Extraction) (process : Processing) :
    Quadratic := by
  obtain ⟨c,hc,N,h⟩ := sides_to_joint (sides_conditional extract process)
  exact ⟨c/3, by positivity, N, fun n hn S => (h n hn S).2⟩

end Lax331100Proofs.Audit
