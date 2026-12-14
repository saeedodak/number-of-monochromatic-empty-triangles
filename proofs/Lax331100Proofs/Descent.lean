import Lax331100Proofs.Bank
import Lax331100Proofs.Residue

namespace Lax331100Proofs.Direct
open Finset Lax331100.Geometry Lax331100.Hull Lax331100.Contacts
variable {n : ℕ} {S : Sample n} {a : Axes S} {d : Split a}
variable {X : Finset (Edge n)} {K H E G l k : ℕ}

theorem smaller {P : Finset (Fin n)} {p : Loc} {b : Bool} (hk : 0 < k)
    (pX : P ⊆ tips (ball X d.pos p k) b) (big : k ≤ G*P.card) :
    (X \ removeSet d X p k b P).card < X.card := by
  have pos : 0 < P.card := by
    by_contra! h
    rw [show P.card = 0 by omega,mul_zero] at big
    omega
  obtain ⟨i,hi⟩ := card_pos.mp pos
  obtain ⟨e,he,rfl⟩ := mem_image.mp (pX hi)
  obtain ⟨m,near⟩ := mem_ball.mp he
  apply card_lt_card
  exact ⟨sdiff_subset,fun sub => (mem_sdiff.mp (sub m)).2
    (removed.mpr ⟨⟨m,near.mono (by omega)⟩,hi⟩)⟩

theorem descent (D : Duo d H) (hn : 2 ≤ n) (ex : Enough E)
    (hg : 1000000 ≤ G) (scale : K = 1000000000000*G) (kn : K ≤ n)
    (hull : ∀ T, Supported S T → G*T.card ≤ n)
    (m : ℕ) (size : X.card ≤ m) (sub : X ⊆ D.E)
    (good : ∀ e ∈ X, GoodAt d hn D.M 1000000 (1000000*G) (d.pos e))
    (ln : l ≤ n) (upper : ∀ t, t ≤ n → Critical d X G t → t ≤ l) :
    2048 * X.card ≤ (bank a X l).card + 2048*((n/K+1)^2 * E^2) := by
  classical
  have kp : 0 < K := by omega
  induction m generalizing X l with
  | zero => omega
  | succ m ih =>
    let U := (Icc K n).filter (Critical d X G)
    by_cases ne : U.Nonempty
    · let k := U.max' ne
      obtain ⟨r,hk⟩ := mem_filter.mp (show k ∈ U from max'_mem _ _)
      obtain ⟨low,high⟩ := mem_Icc.mp r
      have kl := upper k high hk
      have pos := kp.trans_le low
      have top (t) (tn : t ≤ n) (h : Critical d X G t) : t ≤ k := by
        by_cases small : K ≤ t
        · exact le_max' U t (mem_filter.mpr ⟨mem_Icc.mpr ⟨small,tn⟩,h⟩)
        · exact (le_of_not_ge small).trans low
      obtain ⟨e,he,b,P,pX,hp,big⟩ := hk
      have many : 1000000000000 ≤ P.card := by
        apply Nat.le_of_mul_le_mul_right _ (show 0 < G by omega)
        rw [← scale,mul_comm P.card]
        exact low.trans big
      have small (T) (s : T ⊆ tips (ball X d.pos (d.pos e) (3*k)) (!b))
          (ht : Supported S T) : G*T.card ≤ 3*k := by
        by_cases bound : 3*k ≤ n
        · by_contra! large
          have := top (3*k) bound ⟨e,he,!b,T,s,ht,large.le⟩
          omega
        · exact (hull T ht).trans (le_of_not_ge bound)
      have cost := cut_cost D sub hn pos high hg (good e he) pX hp many big small
      have pay := charge (sub.trans D.pairs) pos kl ln pX
      let R := removeSet d X (d.pos e) k b P
      have lt : (X \ R).card < X.card := smaller pos pX big
      have inc : X \ R ⊆ X := sdiff_subset
      have next := ih (X := X \ R) (by omega) (inc.trans sub)
        (fun i hi => good i (inc hi)) high (fun t tn crit => top t tn (crit.mono inc))
      change 2048*R.card ≤ k*P.card at cost
      change k*P.card + (bank a (X \ R) k).card ≤ (bank a X l).card at pay
      have eq : (X \ R).card + R.card = X.card := card_sdiff_add_card_eq_card remove_subset
      omega
    · have h : ¬ Critical d X G K := fun c =>
        ne ⟨K,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,kn⟩,c⟩⟩
      exact (Nat.mul_le_mul_left 2048 (residue ex scale kp h)).trans (Nat.le_add_left _ _)

end Lax331100Proofs.Direct
