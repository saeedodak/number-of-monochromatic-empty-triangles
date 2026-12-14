import Lax331100Proofs.Selection

namespace Lax331100Proofs.Direct
open Finset Lax331100.Geometry Lax331100.Hull Lax331100.Contacts
variable {n : ℕ} {S : Sample n} {a : Axes S} {d : Split a}
variable {X Y : Finset (Edge n)} {k l : ℕ} {p : Loc} {P : Finset (Fin n)} {b : Bool}

-- Active pairs reserve a length-l interval in each incident slope list.
noncomputable def bank (a : Axes S) (X : Finset (Edge n)) (l : ℕ) := by
  classical
  exact (stamps n).filter fun z => ∃ e ∈ X, ∃ b : Bool, tip b e = z.1 ∧
    a.idx z.1 (tip (!b) e) ≤ z.2 ∧ z.2 < a.idx z.1 (tip (!b) e) + l

theorem bank_mono (a : Axes S) (sub : Y ⊆ X) (kl : k ≤ l) :
    bank a Y k ⊆ bank a X l := by
  classical
  intro z hz
  obtain ⟨m,e,he,c,h1,h2,h3⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨m,e,sub he,c,h1,h2,by omega⟩

theorem paid {e : Edge n} (sub : X ⊆ d.A ×ˢ d.B) (hk : 0 < k) (kl : k ≤ l) (ln : l ≤ n)
    (he : e ∈ ball X d.pos p k) (mt : tip b e ∈ P) {t : ℕ}
    (l1 : a.idx (tip b e) (tip (!b) e) ≤ t) (l2 : t < a.idx (tip b e) (tip (!b) e) + k) :
    (tip b e,t) ∈ bank a X l \ bank a (X \ removeSet d X p k b P) k := by
  classical
  obtain ⟨ex,near⟩ := mem_ball.mp he
  have ne := across d (sub ex) (sub ex) b
  have ub := a.idx_lt ne
  refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,mem_range.mpr
    (show t < 2*n by omega)⟩,e,ex,b,rfl,l1,l2.trans_le (Nat.add_le_add_left kl _)⟩,?_⟩
  intro h
  obtain ⟨_,f,hf,c,eq,m1,m2⟩ := mem_filter.mp h
  obtain ⟨fx,notin⟩ := mem_sdiff.mp hf
  change tip c f = tip b e at eq
  have cb : c = b := by
    by_contra v
    have q : b = !c := by cases b <;> cases c <;> simp_all only [Bool.not_true,Bool.not_false]
    exact across d (sub fx) (sub ex) c (eq.trans (congrArg (fun r => tip r e) q))
  subst c
  change a.idx (tip b e) (tip (!b) f) ≤ t at m1
  change t < a.idx (tip b e) (tip (!b) f) + k at m2
  have nf := across d (sub ex) (sub fx) b
  have close := d.step (r := k) ne nf (by omega) (by omega)
  rw [pos_tip,← eq,pos_tip] at close
  exact notin (removed.mpr ⟨⟨fx,(near.trans close).mono (by omega)⟩,eq.symm ▸ mt⟩)

theorem charge (sub : X ⊆ d.A ×ˢ d.B) (hk : 0 < k) (kl : k ≤ l) (ln : l ≤ n)
    (pX : P ⊆ tips (ball X d.pos p k) b) :
    k*P.card + (bank a (X \ removeSet d X p k b P) k).card ≤ (bank a X l).card := by
  classical
  have choose (u) : ∃ t, u ∈ P → ∃ e ∈ ball X d.pos p k,
      tip b e = u ∧ a.idx u (tip (!b) e) = t := by
    by_cases h : u ∈ P
    · obtain ⟨e,he,eq⟩ := mem_image.mp (pX h)
      exact ⟨_,fun _ => ⟨e,he,eq,rfl⟩⟩
    · exact ⟨0,fun m => False.elim (h m)⟩
  let start (u) := Classical.choose (choose u)
  have size : (P ×ˢ range k).card ≤
      (bank a X l \ bank a (X \ removeSet d X p k b P) k).card := by
    apply card_le_card_of_injOn (fun z => (z.1,start z.1 + z.2))
    · rintro ⟨u,i⟩ h
      obtain ⟨hu,hi⟩ := mem_product.mp h
      obtain ⟨e,he,eq,r⟩ := Classical.choose_spec (choose u) hu
      change a.idx u (tip (!b) e) = start u at r
      subst u
      apply paid sub hk kl ln he hu
      · exact r.le.trans (Nat.le_add_right _ _)
      · rw [r]
        exact Nat.add_lt_add_left (mem_range.mp hi) _
    · rintro ⟨u,i⟩ _ ⟨v,j⟩ _ e
      simp only [Prod.mk.injEq] at e ⊢
      obtain ⟨rfl,r⟩ := e
      exact ⟨rfl,Nat.add_left_cancel r⟩
  rw [card_product,card_range,mul_comm,card_sdiff_of_subset
    (bank_mono a sdiff_subset kl)] at size
  have le := card_le_card (bank_mono a (sdiff_subset (s := X) (t := removeSet d X p k b P)) kl)
  omega

end Lax331100Proofs.Direct
