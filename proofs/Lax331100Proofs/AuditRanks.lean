import Lax331100.Excursions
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

theorem hit (f : ℕ → ℤ) {a b : ℕ} (h : a ≤ b) (z : ℤ)
    (lo : f a ≤ z) (hi : z < f b) :
    ∃ t, a ≤ t ∧ t < b ∧ f t ≤ z ∧ z < f (t+1) := by
  induction b with
  | zero => have : a = 0 := by omega
            subst a
            omega
  | succ b ih =>
    by_cases hab : a ≤ b
    · by_cases hb : f b ≤ z
      · exact ⟨b, hab, by omega, hb, hi⟩
      obtain ⟨t, h1, h2, h3⟩ := ih hab (by omega)
      exact ⟨t, h1, by omega, h3⟩
    · have : a = b+1 := by omega
      subst a
      omega

namespace Sweep
open Lax331100.Model.Sweep
variable {α : Type} {N : ℕ} (S : Sweep α N)

/--
---
conclusion: Lax331100.Excursions.excursion
---
Count distinct descending swaps by a double injection.
-/
theorem excursion (v : α) (b : ℤ) (L m : ℕ) (hm : m ≤ N)
    (start : S.r v 0 ≤ b) (peak : b + 2 * (L : ℤ) ≤ S.r v m)
    (finish : S.r v N ≤ b) :
    L * L ≤ (S.band b L).card := by
  have up : ∀ i : Fin L, ∃ t, t < m ∧ S.r v t = b + L + i.val ∧
      S.r v t < S.r v (t+1) := by
    intro i
    have := i.isLt
    obtain ⟨t, _, ht, h1, h2⟩ := hit (S.r v) (Nat.zero_le m)
      (b + L + i.val) (by omega) (by omega)
    have h3 := S.step v t (by omega)
    exact ⟨t,ht,by omega,by omega⟩
  let T (i : Fin L) := Classical.choose (up i)
  have spec (i : Fin L) : T i < m ∧ S.r v (T i) = b + L + i.val ∧
      S.r v (T i) < S.r v (T i+1) := Classical.choose_spec (up i)
  let U (i : Fin L) := S.down (T i)
  have passed (i : Fin L) : S.r (U i) (T i) = S.r v (T i) + 1 ∧
      ∀ s, T i < s → s ≤ N → S.r (U i) s < S.r v s :=
    S.passOver v (T i) (lt_of_lt_of_le (spec i).1 hm) (spec i).2.2
  have inj : Function.Injective U := by
    intro i j eq
    have hi := spec i
    have hj := spec j
    rcases lt_trichotomy (T i) (T j) with h | h | h
    · have x := (passed i).2 (T j) h (by omega)
      rw [eq, (passed j).1] at x
      omega
    · apply Fin.ext
      rw [h] at hi
      omega
    · have x := (passed j).2 (T i) h (by omega)
      rw [← eq, (passed i).1] at x
      omega
  have descent (p : Fin L × Fin L) : ∃ t, t < N ∧ S.down t = U p.1 ∧
      S.r (S.down t) t = b + p.2.val + 1 := by
    obtain ⟨i,j⟩ := p
    have hi := spec i
    have h0 := (passed i).1
    have hN := (passed i).2 N (by omega) le_rfl
    have := j.isLt
    obtain ⟨t, _, ht, h1, h2⟩ := hit (fun s => -S.r (U i) s)
      (show T i ≤ N by omega) (-(b + j.val + 1)) (by omega) (by omega)
    have h3 := S.step (U i) t ht
    have hd := S.uniqueDown (U i) t ht (by omega)
    exact ⟨t,ht,hd,by rw [hd]; dsimp; omega⟩
  let F (p : Fin L × Fin L) := Classical.choose (descent p)
  have hF (p : Fin L × Fin L) : F p < N ∧ S.down (F p) = U p.1 ∧
      S.r (S.down (F p)) (F p) = b + p.2.val + 1 := Classical.choose_spec (descent p)
  have hf : Function.Injective F := by
    intro p q eq
    have hp := hF p
    rw [eq] at hp
    have hq := hF q
    exact Prod.ext (inj (hp.2.1.symm.trans hq.2.1)) (Fin.ext (by omega))
  have sub : ∀ p ∈ (univ : Finset (Fin L × Fin L)), F p ∈ S.band b L := by
    intro p _
    have := hF p
    have := p.2.isLt
    simp only [band, mem_filter, mem_range]
    omega
  simpa using card_le_card_of_injOn F sub hf.injOn
end Sweep
end Lax331100Proofs.Audit
namespace Lax331100Proofs.Audit
open Finset
namespace Wiring
variable {α : Type} {N : ℕ} (W : Wiring α N)

theorem moves (x : α) (t : ℕ) (ht : t < N) :
    (W.r x (t+1) ≤ W.r x t + 1 ∧ W.r x t ≤ W.r x (t+1) + 1) ∧
    (W.r x t < W.r x (t+1) → W.up t = x) ∧
    (W.r x (t+1) < W.r x t → W.dn t = x) := by
  have ha := W.adjacent t ht
  by_cases hu : x = W.up t
  · subst x
    rw [W.ascent t ht]
    exact ⟨by omega, fun _ => rfl, by omega⟩
  by_cases hd : x = W.dn t
  · subst x
    rw [W.descent t ht]
    exact ⟨by omega, by omega, fun _ => rfl⟩
  rw [W.fixed x t ht hu hd]
  omega

theorem stays {t s : ℕ} (hts : t < s) (hs : s ≤ N) :
    W.r (W.dn t) s < W.r (W.up t) s := by
  have ht : t < N := by omega
  have ne : W.dn t ≠ W.up t := by
    intro he
    have := W.adjacent t ht
    rw [he] at this
    omega
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases h : s = t
    · subst s
      rw [W.descent t ht,W.ascent t ht,W.adjacent t ht]
      omega
    have ts : t < s := by omega
    have h0 := ih ts (by omega)
    have h1 := moves W (W.dn t) s (by omega)
    have h2 := moves W (W.up t) s (by omega)
    have h3 : W.r (W.dn t) (s+1) ≠ W.r (W.up t) (s+1) :=
      fun h' => ne (W.inj _ hs h')
    by_contra hn
    exact W.once t s ts (by omega) (h2.2.2 (by omega)).symm (h1.2.1 (by omega)).symm

def sweep : Sweep α N where
  r := W.r
  down := W.dn
  step x t ht := (moves W x t ht).1
  uniqueDown x t ht := (moves W x t ht).2.2
  passOver x t ht h := by
    have eq := (moves W x t ht).2.1 h
    subst x
    exact ⟨W.adjacent t ht,fun _ l r => stays W l r⟩

/- After negating ranks for the opposite orientation the same estimate
applies. Here b is any upper bound on the two endpoint ranks. -/
/--
---
conclusion: Lax331100.Excursions.confinement
---
Deduce the sweep conditions from adjacent swaps without recrossings.
-/
theorem confinement (v : α) (b : ℤ) (L : ℕ) (start : W.r v 0 ≤ b)
    (finish : W.r v N ≤ b) (few : ((sweep W).band b L).card < L*L) :
    ∀ m ≤ N, W.r v m < b + 2 * (L : ℤ) := by
  intro m hm
  exact lt_of_not_ge (fun h => (not_le.mpr few) (Sweep.excursion (sweep W) v b L m hm start h finish))
end Wiring
end Lax331100Proofs.Audit
namespace Lax331100Proofs.Audit
open Finset
variable {n : ℕ}

namespace Strip
variable (D : Strip n)

theorem once (i : Fin n) (t s : ℕ) (ht : t < D.len i) (hs : s < D.len i)
    (eq : D.other i t = D.other i s) (ne : D.slope i ≠ D.slope (D.other i t)) :
    t = s := by
  have a := D.equal i t ht
  have b := D.equal i s hs
  dsimp only at a b
  rw [← eq] at b
  have mul : (D.slope i - D.slope (D.other i t)) * (D.z i t - D.z i s) = 0 := by
    linarith only [a,b]
  have same := sub_eq_zero.mp ((mul_eq_zero.mp mul).resolve_left (sub_ne_zero.mpr ne))
  rcases lt_trichotomy t s with h | h | h
  · exact False.elim ((D.order i t s h hs).ne same)
  · exact h
  · exact False.elim ((D.order i s t h ht).ne same.symm)

theorem end_order (i : Fin n) (t : ℕ) (ht : t < D.len i)
    (up : D.r i t < D.r i (t+1)) :
    D.r (D.other i t) (D.len (D.other i t)) ≤ D.r i (D.len i) := by
  let j := D.other i t
  have eq : D.slope i * D.z i t + D.intercept i =
      D.slope j * D.z i t + D.intercept j := D.equal i t ht
  have slope : D.slope j < D.slope i := (D.rise i t ht up).1
  have below : D.slope j * D.stop i + D.intercept j < D.curve (D.stop i) := by
    linarith only [eq,D.meets i,mul_pos (sub_pos.mpr slope) (sub_pos.mpr (D.before i t ht))]
  have ord : D.stop j < D.stop i := by
    by_contra! h
    have := D.mono.monotone h
    linarith only [this,below,D.meets j,
      mul_le_mul_of_nonpos_left h (D.neg j).le]
  change D.r j (D.len j) ≤ _
  rw [D.last j,D.last i]
  apply Int.ofNat_le.mpr
  apply card_le_card
  intro x hx
  have hx' := (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_univ _,by
    linarith only [hx',D.mono ord,mul_le_mul_of_nonpos_left ord.le (D.neg x).le]⟩

/--
---
conclusion: Lax331100.Excursions.direct
---
Count crossing pairs by their different falling lines and levels.
-/
theorem direct (i : Fin n) (b : ℤ) (L m : ℕ) (hm : m ≤ D.len i)
    (start : D.r i 0 ≤ b) (peak : b + 2 * (L : ℤ) ≤ D.r i m)
    (finish : D.r i (D.len i) ≤ b) :
    L * L ≤ (D.events b L).card := by
  classical
  have up : ∀ a : Fin L, ∃ t, t < D.len i ∧ D.r i t = b + L + a.val ∧
      D.r i t < D.r i (t+1) := by
    intro a
    have := a.isLt
    obtain ⟨t,_,ht,h1,h2⟩ := hit (D.r i) (Nat.zero_le m)
      (b + L + a.val) (by omega) (by omega)
    have := D.step i t (by omega)
    exact ⟨t,by omega,by omega,by omega⟩
  let T (a : Fin L) := Classical.choose (up a)
  have spec (a : Fin L) : T a < D.len i ∧ D.r i (T a) = b + L + a.val ∧
      D.r i (T a) < D.r i (T a+1) := Classical.choose_spec (up a)
  let U (a : Fin L) := D.other i (T a)
  have inj : Function.Injective U := by
    intro a c h
    have ha := spec a
    have hc := spec c
    have et := once D i _ _ ha.1 hc.1 h (D.rise i _ ha.1 ha.2.2).1.ne'
    rw [et] at ha
    exact Fin.ext (by omega)
  let M := fun p : Fin L × Fin L => D.len (U p.1)
  have descent (p : Fin L × Fin L) : ∃ t, t < M p ∧
      D.r (U p.1) (t+1) < D.r (U p.1) t ∧ D.r (U p.1) t = b + p.2.val + 1 := by
    have h := spec p.1
    have low : D.r (U p.1) (M p) ≤ b := (end_order D i _ h.1 h.2.2).trans finish
    have high : ∃ s, s < M p ∧ D.r (U p.1) s = D.r i (T p.1) + 1 :=
      (D.rise i _ h.1 h.2.2).2
    obtain ⟨s,hs,h0⟩ := high
    have := p.2.isLt
    obtain ⟨t,_,ht,h1,h2⟩ := hit (fun t => -D.r (U p.1) t) hs.le
      (-(b + p.2.val + 1)) (by omega) (by omega)
    have := D.step (U p.1) t ht
    exact ⟨t,ht,by omega,by omega⟩
  let W (p : Fin L × Fin L) := Classical.choose (descent p)
  have hw (p : Fin L × Fin L) : W p < D.len (U p.1) ∧
      D.r (U p.1) (W p+1) < D.r (U p.1) (W p) ∧
      D.r (U p.1) (W p) = b + p.2.val + 1 := Classical.choose_spec (descent p)
  let F (p : Fin L × Fin L) := (U p.1,D.other (U p.1) (W p))
  have hf : Function.Injective F := by
    rintro ⟨a,c⟩ ⟨a',c'⟩ eq
    obtain ⟨h1,h2⟩ := Prod.mk.inj eq
    have haa : a = a' := inj h1
    subst a'
    have h := hw (a,c)
    have h' := hw (a,c')
    have et := once D _ _ _ h.1 h'.1 h2 (D.fall _ _ h.1 h.2.1).ne
    rw [et] at h
    dsimp only at h h'
    exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  have sub : ∀ p ∈ (univ : Finset (Fin L × Fin L)), F p ∈ D.events b L := by
    intro p _
    have h := hw p
    have := p.2.isLt
    exact mem_filter.mpr ⟨mem_univ _,W p,h.1,rfl,h.2.1,by change b < D.r (U p.1) (W p); omega,
      by change D.r (U p.1) (W p) ≤ b + L; omega⟩
  simpa using card_le_card_of_injOn F sub hf.injOn
end Strip
end Lax331100Proofs.Audit
namespace Lax331100Proofs.Audit.Strip
open Finset
variable {n : ℕ} (D : Strip n)

/--
---
conclusion: Lax331100.Excursions.no_reverse
---
The falling direction determines the order of the slopes.
-/
theorem no_reverse {b : ℤ} {L : ℕ} {u v : Fin n} (h : (u,v) ∈ D.events b L) :
    (v,u) ∉ D.events b L := by
  classical
  intro h'
  obtain ⟨t,ht,eq,hf,_⟩ := (mem_filter.mp h).2
  obtain ⟨s,hs,eq',hf',_⟩ := (mem_filter.mp h').2
  have a := D.fall _ _ ht hf
  have a' := D.fall _ _ hs hf'
  rw [eq] at a
  rw [eq'] at a'
  exact lt_asymm a a'
end Lax331100Proofs.Audit.Strip
