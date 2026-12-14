import Lax331100.Reduction
import Lax331100Proofs.AuditBridge
import Lax331100Proofs.Observations
import Lax331100Proofs.Contacts

namespace Lax331100Proofs.Reduction
open Finset Lax331100.Geometry Lax331100.Model Lax331100.Contacts
open Lax331100.Reduction Lax331100.Counting Lax331100.Hull

variable {n : ℕ} {S : Sample n} {B : Finset (Pair n)}

-- Codes that are never used can have repeated labels. Give those the
-- original chart so that the chart function is total and injective.
noncomputable def coords (S : Sample n) (c : Code n) : Fin n → Point := by
  classical
  exact if D S c.2.2.1 c.2.1 c.2.2.2 ≠ 0 then Chart.chart S c.2.1 c.2.2.1 c.2.2.2
    else S.pt

noncomputable def toCoding (h : Records S B) : Coding B := by
  classical
  refine { cells := h.cells
           labels := h.labels
           codes := h.codes
           fit := h.fit
           chart := coords S
           one := ?_
           y := h.y
           record := ?_
           gp := ?_
           m := h.m
           pos := h.pos
           rich := h.rich }
  · intro c
    unfold coords
    split
    · exact Chart.distinct S (by assumption)
    · exact S.distinct
  · intro b hb c hc
    obtain ⟨d,a⟩ := h.record b hb c hc
    rw [coords,if_pos (Chart.nonzero S a)]
    exact ⟨_,Chart.normalize S a⟩
  · intro b hb e he c hc hc' ne
    obtain ⟨d,a⟩ := h.record b hb c hc
    obtain ⟨d',a'⟩ := h.record e he c hc'
    rw [coords,if_pos (Chart.nonzero S a)]
    exact Chart.gp S a a' ne

/--
---
conclusion: Lax331100.Reduction.code_bound
---
Normalize each recorded triple, then apply the disjoint code count.
-/
theorem code_bound (h : Records S B) :
    B.card * h.m ≤ ∑ q ∈ h.cells, (h.labels q).card ^ 3 :=
  Audit.Coding.count (toCoding h)

/--
---
conclusion: Lax331100.Reduction.extraction_of_produce
---
Supply the chart, frame and small-hull fields of the corrected audit
from a batch, after increasing the size and inverse-density thresholds.
-/
theorem extraction_of_produce (make : Produce) : Extraction := by
  obtain ⟨R,r,makeR⟩ := make
  refine ⟨R,r,?_⟩
  intro H h
  obtain ⟨K,N,k,get⟩ := makeR H h
  let M := 24*K + 32*H^2
  refine ⟨M, N+24*K+8*H, by unfold M; omega, ?_⟩
  intro m hm S low
  have h1 : 24*K*S.sides.card < m^2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 24*K ≤ M by unfold M; omega)) low
  have h2 : K*S.sides.card < m^2 :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega : K ≤ 24*K)) h1
  obtain ⟨Q,same,⟨D⟩⟩ := get m (by omega) S h2 (few (by omega) h1.le)
  have size (T) (ht : Supported Q T) : H*T.card ≤ m := by
    by_contra! big
    have le := (large_hull Q T ht H (by omega) big.le).1
    rw [← sides_unchanged same] at le
    exact low.not_ge (le.trans (Nat.mul_le_mul_right _ (by unfold M; omega)))
  let net : Network Q R H :=
    ⟨D.pairs,D.bases,D.dense,D.split,D.x_unique,D.off_axis,size⟩
  refine ⟨Q,net,toCoding D.data,D.budget,?_⟩
  intro p hp
  obtain ⟨v,hv,⟨rep⟩⟩ := D.repeated p hp
  exact ⟨v,hv,⟨Observations.frame Q rep⟩⟩

/--
---
conclusion: Lax331100.Reduction.joint_conditional
---
The two remaining geometric inputs are ordinary arguments of the
theorem. The audit contradiction gives a uniform constant for sides
and hence the joint conclusion of the paper.
-/
theorem joint_conditional (make : Produce) (process : Processing) : JointBound :=
  sides_to_joint (Audit.sides_conditional (extraction_of_produce make) process)

end Lax331100Proofs.Reduction
