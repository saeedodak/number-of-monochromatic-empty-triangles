import Lax331100Proofs.Descent

namespace Lax331100Proofs.Direct
open Finset Lax331100.Geometry Lax331100.Hull Lax331100.Contacts
variable {n : ℕ} {S : Sample n} {a : Axes S} {d : Split a}
variable {H G E K : ℕ}

theorem keep_centers (D : Duo d H) (hn : 2 ≤ n) (hH : H = 1000000*(1000000*G)) :
    ∃ F ⊆ D.E, n^2 ≤ 64*F.card ∧
      ∀ e ∈ F, GoodAt d hn D.M 1000000 (1000000*G) (d.pos e) := by
  classical
  have inj : Set.InjOn d.pos (↑D.E) := fun _ h _ g => d.pos_inj (D.pairs h) (D.pairs g)
  obtain ⟨L,_,lc,lg⟩ := prune (stamps n) (d.place hn) 1000000 1 inj
  obtain ⟨R,_,rc,rg⟩ := prune D.M d.pos 1 (1000000*G) inj
  refine ⟨D.E \ (L ∪ R),sdiff_subset,?_,?_⟩
  · rw [stamp_count] at lc
    have sparse := D.sparse
    subst H
    rw [mul_assoc 1000000 (1000000*G)] at sparse
    rw [mul_assoc 1100 (1000000*G)] at rc
    have cov : D.E ⊆ (D.E \ (L ∪ R)) ∪ (L ∪ R) := by
      intro i hi
      by_cases m : i ∈ L ∪ R
      · exact mem_union_right _ m
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,m⟩)
    have c := (card_le_card cov).trans (card_union_le _ _)
    have u := card_union_le L R
    have dense := D.dense
    omega
  · intro i hi k hk
    obtain ⟨m,e⟩ := mem_sdiff.mp hi
    have g := lg i m (fun t => e (mem_union_left _ t)) k hk
    have f := rg i m (fun t => e (mem_union_right _ t)) k hk
    rw [one_mul] at g f
    exact ⟨g,f⟩

theorem small_tail (kn : K ≤ n) (big : 200*E ≤ K) :
    10000*((n/K+1)^2 * E^2) ≤ n^2 := by
  have h := Nat.mul_le_mul_right (n/K+1) big
  rw [mul_add K,mul_one] at h
  have z : 100*((n/K+1)*E) ≤ n := by
    rw [mul_comm (n/K+1),← mul_assoc]
    rw [show 200*E*(n/K+1) = 2*(100*E*(n/K+1)) by ring] at h
    have := Nat.mul_div_le n K
    omega
  apply le_trans _ (Nat.pow_le_pow_left z 2)
  rw [mul_pow,mul_pow]
  exact le_rfl

theorem impossible (D : Duo d H) (hn : 2 ≤ n) (ex : Enough E)
    (hg : 1000000 ≤ G) (scale : K = 1000000000000*G) (kn : K ≤ n)
    (big : 200*E ≤ K) (hH : H = 1000000*(1000000*G))
    (hull : ∀ T, Supported S T → G*T.card ≤ n) : False := by
  obtain ⟨F,sub,dense,good⟩ := keep_centers D hn hH
  have up := descent D hn ex hg scale kn hull F.card le_rfl sub good le_rfl
    (fun _ h _ => h)
  have pay : (bank a F n).card ≤ 2*n^2 := (card_le_card (filter_subset _ _)).trans_eq stamp_count
  have tail := small_tail kn big
  have pos : 0 < n^2 := by positivity
  omega

end Lax331100Proofs.Direct
