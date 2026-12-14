import Lax331100Proofs.Partition

namespace Lax331100Proofs.Direct
open Finset Lax331100.Geometry Lax331100.Contacts
variable {n : ℕ} {S : Sample n} {a : Axes S}

namespace Split
variable (d : Split a)

noncomputable def failed (h : ℕ) :=
  (range h).biUnion fun q => (d.zone (n/h+1) q).missing
noncomputable def walls (h : ℕ) :=
  (range h).biUnion fun q => d.block (n/h+1) q ×ˢ d.block (n/h+1) q

theorem service {h : ℕ} (hh : 0 < h) {p y : Fin n} (hp : p ∈ d.A) (hy : y ∈ d.B)
    (ok : (p,y) ∉ d.failed h) : ∃ v, (y,v) ∈ d.walls h ∧ Contact S p y v := by
  classical
  let m := n/h+1
  let q := d.group m y
  have bound : q ∈ range h := by
    have e : d.B.card ≤ n := by simpa using card_le_univ d.B
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _ : 0 < m)).mpr
      (((index_bound a.x hy).trans_le e).trans (Nat.lt_mul_div_succ n hh)))
  have mem : y ∈ d.block m q := mem_filter.mpr ⟨hy,rfl⟩
  have ex : (d.zone m q).Served p y := by
    by_contra v
    exact ok (mem_biUnion.mpr ⟨q,bound,mem_filter.mpr ⟨mem_product.mpr ⟨hp,mem⟩,v⟩⟩)
  obtain ⟨v,hv,c⟩ := ex
  exact ⟨v,mem_biUnion.mpr ⟨q,bound,mem_product.mpr ⟨mem,hv⟩⟩,c⟩

theorem wall_bound (h : ℕ) :
    (d.walls h).card ≤ h * (n/h+1)^2 := by
  apply (union_est _ _ ((n/h+1)^2) ?_).trans (by rw [card_range])
  intro q _
  have s := d.block_size (show 0 < n/h + 1 from Nat.succ_pos _) q
  rw [card_product,sq]
  exact Nat.mul_le_mul s s

theorem failed_bound (h : ℕ) :
    (d.failed h).card ≤ h * (100 * (S.sides.card + n) + 4*(n/h+1)^2) := by
  apply (union_est _ _ (100 * (S.sides.card + n) + 4*(n/h+1)^2) ?_).trans (by rw [card_range])
  intro q _
  exact (d.zone _ _).coverage.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (d.block_size (Nat.succ_pos _) q) 2)) _)

end Split

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Duo (d : Split a) (H : ℕ) where
  E : Finset (Edge n)
  M : Finset (Edge n)
  pairs : E ⊆ d.A ×ˢ d.B
  dense : n^2 ≤ 32*E.card
  sparse : H*M.card ≤ n^2
  left : ∀ i ∈ E, ∃ v, (i.2,v) ∈ M ∧ Contact S i.1 i.2 v
  right : ∀ i ∈ E, ∃ v, (i.1,v) ∈ M ∧ Contact S i.2 i.1 v

namespace Split

theorem arithmetic (h : ℕ) (large : 4096 ≤ h) (size : 25600*h ≤ n)
    (thin : 25600*h*S.sides.card < n^2) :
    64 * (h * (100 * (S.sides.card+n) + 4 * (n/h+1)^2)) ≤ n^2 ∧
    h * (h * (n/h+1)^2) ≤ 4 * n^2 := by
  have hh : 0 < h := by omega
  have sqb : h * (h * (n/h+1)^2) ≤ 4*n^2 := by
    have l : h * (n/h+1) ≤ 2*n := by
      rw [mul_add,mul_one]
      have := Nat.mul_div_le n h
      omega
    calc
      _ = (h * (n/h+1))^2 := by ring
      _ ≤ (2*n)^2 := Nat.pow_le_pow_left l _
      _ = _ := by ring
  have b := (Nat.mul_le_mul_right (h * (n/h+1)^2) large).trans sqb
  have g : 25600*h*n ≤ n^2 := by rw [sq]; exact Nat.mul_le_mul_right _ size
  refine ⟨?_,sqb⟩
  rw [show 64 * (h * (100 * (S.sides.card+n) + 4*(n/h+1)^2)) =
       6400*(h*S.sides.card)+6400*(h*n)+256*(h*(n/h+1)^2) by ring]
  rw [mul_assoc] at g thin
  omega

theorem duo (d : Split a) (H h : ℕ) (large : 4096 ≤ h) (hh : 8*H ≤ h)
    (size : 25600*h ≤ n) (thin : 25600*h*S.sides.card < n^2) : Nonempty (Duo d H) := by
  let bad := d.failed h ∪ (d.rev.failed h).image Prod.swap
  let E := (d.A ×ˢ d.B) \ bad
  let M := d.walls h ∪ d.rev.walls h
  obtain ⟨f,w⟩ := arithmetic h large size thin
  have b : 64*bad.card ≤ 2*n^2 := by
    have l := (Nat.mul_le_mul_left 64 (d.failed_bound h)).trans f
    have r := (Nat.mul_le_mul_left 64 (d.rev.failed_bound h)).trans f
    have eq : bad.card ≤ (d.failed h).card + (d.rev.failed h).card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
    omega
  have full : n^2 ≤ 9 * (d.A ×ˢ d.B).card := by
    rw [sq,card_product]
    exact (Nat.mul_le_mul d.manyA d.manyB).trans_eq (by ring)
  have rem : (d.A ×ˢ d.B).card ≤ E.card + bad.card := by
    apply (card_le_card _).trans (card_union_le E bad)
    intro i hi
    by_cases q : i ∈ bad
    · exact mem_union_right _ q
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,q⟩)
  have dense : n^2 ≤ 32*E.card := by omega
  have sparse : H*M.card ≤ n^2 := by
    have q := (Nat.mul_le_mul_right (h*(n/h+1)^2) hh).trans w
    rw [mul_assoc] at q
    have l := (card_union_le _ _).trans (Nat.add_le_add (d.wall_bound h) (d.rev.wall_bound h))
    have r := Nat.mul_le_mul_left H l
    rw [mul_add] at r
    unfold M
    omega
  refine ⟨⟨E,M,sdiff_subset,dense,sparse,?_,?_⟩⟩
  · intro i hi
    obtain ⟨t,v⟩ := mem_sdiff.mp hi
    obtain ⟨u,j⟩ := mem_product.mp t
    obtain ⟨l,w,c⟩ := d.service (h := h) (by omega) u j (fun g => v (mem_union_left _ g))
    exact ⟨l,mem_union_left _ w,c⟩
  · intro i hi
    obtain ⟨t,v⟩ := mem_sdiff.mp hi
    obtain ⟨u,j⟩ := mem_product.mp t
    obtain ⟨l,w,c⟩ := d.rev.service (h := h) (by omega) j u
      (fun g => v (mem_union_right _ (mem_image.mpr ⟨_,g,rfl⟩)))
    exact ⟨l,mem_union_right _ w,c⟩

end Split
end Lax331100Proofs.Direct
