import Lax331100Proofs.Partners

namespace Lax331100Proofs.Direct
open Finset Lax331100.Geometry Lax331100.Hull Lax331100.Contacts
variable {n : ℕ} {S : Sample n} {a : Axes S} {d : Split a}
variable {X M : Finset (Edge n)} {k G : ℕ} {p : Loc}

theorem div_band {t b k : ℕ} (h : 0 < k) (e : t / k = b) :
    k*b ≤ t ∧ t < k*b+k := by
  subst b
  constructor
  · exact Nat.mul_div_le t k
  · have := Nat.lt_mul_div_succ t h
    rwa [Nat.mul_add,Nat.mul_one] at this

theorem band_close {i j k : ℕ} (h : 0 < k) (e : i/k = j/k) :
    i ≤ j+k ∧ j ≤ i+k := by
  have x := div_band h e
  have y := div_band (t := j) h rfl
  omega

noncomputable def touched (a : Axes S) (k : ℕ) (X : Finset (Edge n)) :=
  X.image (fun e => (e.2,a.idx e.2 e.1 / k))

theorem touched_bound (hn : 2 ≤ n) (hk : 0 < k) (kn : k ≤ n)
    (good : GoodAt d hn M 1000000 (1000000*G) p)
    (near : ∀ e ∈ X, Near p (d.pos e) (3*k)) (ne : ∀ e ∈ X, e.2 ≠ e.1) :
    (touched a k X).card ≤ 1000000*k := by
  let f (z : Stamp n × ℕ) : Stamp n := (z.1.1,k*z.1.2 + z.2)
  have size : ((touched a k X) ×ˢ range k).card ≤
      (ball (stamps n) (d.place hn) p (8*k)).card := by
    apply card_le_card_of_injOn f
    · rintro ⟨⟨v,b⟩,t⟩ h
      obtain ⟨m,r⟩ := mem_product.mp h
      obtain ⟨⟨u,j⟩,e,eq⟩ := mem_image.mp m
      change (j,a.idx j u / k) = (v,b) at eq
      obtain ⟨eqv,eqb⟩ := Prod.mk.inj eq
      subst v
      subst b
      have m1 := mem_range.mp r
      have m2 := div_band (t := a.idx j u) hk rfl
      have dif : j ≠ u := ne (u,j) e
      have m3 := a.idx_lt dif
      apply mem_ball.mpr
      refine ⟨mem_product.mpr ⟨mem_univ _,mem_range.mpr ?_⟩,?_⟩
      · dsimp [f]; omega
      · have nh : Near p (d.atPair u j) (3*k) := near (u,j) e
        rw [d.swap] at nh
        exact (nh.trans (d.place_near hn (r := k) (s := k*(a.idx j u / k)+t) dif
          (by omega) (by omega))).mono (by omega)
    · rintro ⟨⟨u,b⟩,t⟩ hx ⟨⟨v,c⟩,s⟩ hy e
      have ht : t < k := mem_range.mp (mem_product.mp hx).2
      have hs : s < k := mem_range.mp (mem_product.mp hy).2
      simp only [f,Prod.mk.injEq] at e ⊢
      have bc : b = c := by
        rcases lt_trichotomy b c with l | l | l
        · have g := Nat.mul_le_mul_left k (show b+1 ≤ c from l)
          rw [Nat.mul_add,Nat.mul_one] at g; omega
        · exact l
        · have g := Nat.mul_le_mul_left k (show c+1 ≤ b from l)
          rw [Nat.mul_add,Nat.mul_one] at g; omega
      subst c
      exact ⟨⟨e.1,rfl⟩,by omega⟩
  rw [card_product,card_range] at size
  apply Nat.le_of_mul_le_mul_right _ hk
  exact size.trans ((good k hk).1.trans_eq (by ring))

theorem wall_near {u v w : Fin n} (hk : 0 < k) (near : Near p (d.atPair u v) (3*k))
    (vu : v ≠ u) (c : Contact S u v w) (e : a.idx v w / k = a.idx v u / k) :
    Near p (d.atPair v w) (8*k) := by
  have vw : v ≠ w := by
    obtain ⟨_,_,_,pos,_⟩ := c
    rintro rfl
    simp [side,orient] at pos
  rw [d.swap] at near
  obtain ⟨x,y⟩ := band_close hk e
  exact (near.trans (d.step vu vw y x)).mono (by omega)

end Lax331100Proofs.Direct
