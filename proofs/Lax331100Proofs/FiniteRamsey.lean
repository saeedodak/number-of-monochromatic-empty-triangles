import Lax331100Proofs.Corners

namespace Lax331100Proofs.Direct
open Finset Lax331100.Geometry Lax331100.Hull Lax331100.Contacts
variable {n : ℕ} {S : Sample n} {a : Axes S} {d : Split a}
namespace Ramsey
def size (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => f (size f m) + 1

theorem extend (Q : Bool → Finset (Fin n) → Prop) (f : ℕ → ℕ)
    (base : ∀ c, Q c ∅)
    (step : ∀ m i (Z : Finset (Fin n)), (∀ z ∈ Z, i < z) → f m ≤ Z.card →
      ∃ c, ∃ T ⊆ Z, m ≤ T.card ∧ ∀ U ⊆ T, Q c U → Q c (insert i U))
    (l r b : ℕ) (lr : r+b ≤ l) (X : Finset (Fin n)) (big : size f l ≤ X.card) :
    (∃ U ⊆ X, r ≤ U.card ∧ Q true U) ∨ ∃ U ⊆ X, b ≤ U.card ∧ Q false U := by
  induction l generalizing r b X with
  | zero => exact .inl ⟨∅,empty_subset _,by omega,base _⟩
  | succ l ih =>
    by_cases hr : r = 0
    · exact .inl ⟨∅,empty_subset _,by omega,base _⟩
    by_cases hb : b = 0
    · exact .inr ⟨∅,empty_subset _,by omega,base _⟩
    rw [size] at big
    let i := X.min' (card_pos.mp (by omega))
    have mi : i ∈ X := min'_mem _ _
    have rest : f (size f l) ≤ (X.erase i).card := by rw [card_erase_of_mem mi]; omega
    obtain ⟨c,T,sub,large,add⟩ := step _ i (X.erase i) (fun z hz =>
      lt_of_le_of_ne (min'_le _ z (mem_erase.mp hz).2) (mem_erase.mp hz).1.symm) rest
    have tx := sub.trans (erase_subset _ _)
    have inc (U) (s : U ⊆ T) : (insert i U).card = U.card+1 :=
      card_insert_of_notMem (fun g => notMem_erase i X (sub (s g)))
    cases c with
    | true =>
      rcases ih (r-1) b (by omega) T large with ⟨U,u,t,q⟩ | ⟨U,u,t,q⟩
      · exact .inl ⟨_,insert_subset mi (u.trans tx),by rw [inc U u]; omega,add U u q⟩
      · exact .inr ⟨_,u.trans tx,t,q⟩
    | false =>
      rcases ih r (b-1) (by omega) T large with ⟨U,u,t,q⟩ | ⟨U,u,t,q⟩
      · exact .inl ⟨_,u.trans tx,t,q⟩
      · exact .inr ⟨_,insert_subset mi (u.trans tx),by rw [inc U u]; omega,add U u q⟩

def pairN (m : ℕ) := size (fun t => 2*t) (m+m)
def tripleN (m : ℕ) := size pairN (m+m)

theorem pairs (m : ℕ) (Z : Finset (Fin n)) (big : pairN m ≤ Z.card)
    (g : Fin n → Fin n → Bool) :
    ∃ c, ∃ U ⊆ Z, m ≤ U.card ∧ ∀ i ∈ U, ∀ j ∈ U, i < j → g i j = c := by
  let Q (c : Bool) (U : Finset (Fin n)) :=
    ∀ i ∈ U, ∀ j ∈ U, i < j → g i j = c
  suffices h : (∃ U ⊆ Z, m ≤ U.card ∧ Q true U) ∨ ∃ U ⊆ Z, m ≤ U.card ∧ Q false U by
    exact h.elim (fun v => ⟨_,v⟩) (fun v => ⟨_,v⟩)
  apply extend Q (fun t => 2*t) (by simp [Q]) _ (m+m) m m le_rfl Z big
  intro t i X lo hx
  have pick : ∃ c, t ≤ (X.filter fun z => g i z = c).card := by
    have h := card_filter_add_card_filter_not (s := X) (fun z => g i z = true)
    simp only [Bool.not_eq_true] at h
    by_cases u : t ≤ (X.filter fun z => g i z = true).card
    · exact ⟨true,u⟩
    · exact ⟨false,by omega⟩
  obtain ⟨c,hc⟩ := pick
  refine ⟨c,_,filter_subset _ _,hc,?_⟩
  intro U sub q j mj k mk lt
  have jk : k ∈ U := (mem_insert.mp mk).resolve_left (by
    rintro rfl
    rcases mem_insert.mp mj with rfl | z
    · exact lt_irrefl _ lt
    · exact (lo j (mem_filter.mp (sub z)).1).not_gt lt)
  rcases mem_insert.mp mj with rfl | jU
  · exact (mem_filter.mp (sub jk)).2
  · exact q j jU k jk lt

theorem triples (m : ℕ) (Z : Finset (Fin n)) (big : tripleN m ≤ Z.card)
    (g : Fin n → Fin n → Fin n → Bool) :
    ∃ c, ∃ U ⊆ Z, m ≤ U.card ∧ ∀ i ∈ U, ∀ j ∈ U, ∀ k ∈ U, i < j → j < k → g i j k = c := by
  let Q (c : Bool) (U : Finset (Fin n)) :=
    ∀ i ∈ U, ∀ j ∈ U, ∀ k ∈ U, i < j → j < k → g i j k = c
  suffices h : (∃ U ⊆ Z, m ≤ U.card ∧ Q true U) ∨ ∃ U ⊆ Z, m ≤ U.card ∧ Q false U by
    exact h.elim (fun v => ⟨_,v⟩) (fun v => ⟨_,v⟩)
  apply extend Q pairN (by simp [Q]) _ (m+m) m m le_rfl Z big
  intro t i X lo hx
  obtain ⟨c,T,tx,ht,eq⟩ := pairs t X hx (g i)
  refine ⟨c,T,tx,ht,?_⟩
  intro U sub q j mj k mk l ml jk kl
  have le : i ≤ j := (mem_insert.mp mj).elim (fun e => e.symm.le)
    (fun z => (lo j (tx (sub z))).le)
  have kU := (mem_insert.mp mk).resolve_left (le.trans_lt jk).ne'
  have lU := (mem_insert.mp ml).resolve_left ((le.trans_lt jk).trans kl).ne'
  rcases mem_insert.mp mj with rfl | jU
  · exact eq k (sub kU) l (sub lU) kl
  · exact q j jU k kU l lU jk kl

end Ramsey
end Lax331100Proofs.Direct
