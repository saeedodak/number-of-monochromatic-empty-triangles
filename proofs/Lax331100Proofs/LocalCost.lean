import Lax331100Proofs.Touched

namespace Lax331100Proofs.Direct
open Finset Lax331100.Geometry Lax331100.Hull Lax331100.Contacts
variable {n : ℕ} {S : Sample n} {a : Axes S} {d : Split a}

theorem cost_math {k G P B L R : ℕ} (hg : 1000000 ≤ G) (hp : 1000000000000 ≤ P)
    (big : k ≤ G*P) (b : B ≤ 1000000*k) (l : 1000000*G*L ≤ k^2)
    (r : G*R ≤ P*(3*k)) : 2048*(B*6+L*4+R) ≤ k*P := by
  have x := Nat.mul_le_mul_right k hp
  rw [mul_comm P k] at x
  have y := Nat.mul_le_mul_left k big
  rw [← mul_assoc,mul_comm k G,mul_assoc] at y
  have z : 1000000*L ≤ k*P := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < G by omega)
    rw [sq] at l
    exact (show G*(1000000*L) = 1000000*G*L by ring).le.trans (l.trans y)
  have w := (Nat.mul_le_mul_right R hg).trans r
  rw [show P*(3*k) = 3*(k*P) by ring] at w
  omega

variable {X M : Finset (Edge n)} {k G : ℕ} {p : Loc} {P : Finset (Fin n)}

theorem local_cost (hn : 2 ≤ n) (hk : 0 < k) (kn : k ≤ n) (hg : 1000000 ≤ G)
    (good : GoodAt d hn M 1000000 (1000000*G) p)
    (hp : Supported S P) (size : 1000000000000 ≤ P.card) (big : k ≤ G*P.card)
    (near : ∀ e ∈ X, Near p (d.pos e) (3*k)) (first : ∀ e ∈ X, e.1 ∈ P)
    (sep : ∀ e ∈ X, Apart a e.2 P)
    (wit : ∀ e ∈ X, ∃ w, (e.2,w) ∈ M ∧ Contact S e.1 e.2 w)
    (small : ∀ T ⊆ X.image Prod.snd, Supported S T → G*T.card ≤ 3*k) :
    2048*X.card ≤ k*P.card := by
  classical
  let T := X.image Prod.snd
  let B := touched a k X
  let L := (ball M d.pos p (8*k)).filter fun e => e.1 ∈ T
  let Out := B.biUnion fun e => outer a P k e ×ˢ {e.1}
  let Inn := L.biUnion fun e => inner a P e ×ˢ {e.1}
  let R := P.biUnion fun u => {u} ×ˢ partners S P T u
  have bs : B.card ≤ 1000000*k := touched_bound hn hk kn good near
    (fun e he => (sep e he).ne (first e he))
  have ls : 1000000*G*L.card ≤ k^2 :=
    (Nat.mul_le_mul_left _ (card_filter_le _ _)).trans (good k hk).2
  have os : Out.card ≤ B.card * 6 := by
    apply union_est
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    rw [card_product,card_singleton,mul_one]
    exact outer_count (sep i hi) k _
  have ins : Inn.card ≤ L.card * 4 := by
    apply union_est
    rintro ⟨v,w⟩ he
    obtain ⟨e,heX,eq⟩ := mem_image.mp (mem_filter.mp he).2
    change e.2 = v at eq
    subst v
    rw [card_product,card_singleton,mul_one]
    exact inner_count (sep e heX) w
  have rs : G*R.card ≤ P.card * (3*k) := by
    apply (Nat.mul_le_mul_left G (card_biUnion_le : R.card ≤
      ∑ u ∈ P, ({u} ×ˢ partners S P T u).card)).trans
    rw [mul_sum]
    apply (sum_le_sum (g := fun _ => 3*k) ?_).trans (sum_const_nat (fun _ _ => rfl)).le
    intro u hu
    rw [card_product,card_singleton,one_mul]
    exact small _ (filter_subset _ _) (partner_support hp (by omega) hu T)
  have sub : X ⊆ Out ∪ Inn ∪ R := by
    rintro ⟨u,v⟩ he
    have hu : u ∈ P := first (u,v) he
    have hv : v ∈ T := mem_image_of_mem Prod.snd he
    have ap : Apart a v P := sep (u,v) he
    obtain ⟨w,wm,c⟩ := wit (u,v) he
    by_cases out : u ∈ outer a P k (v,a.idx v u / k)
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr
        ⟨_,mem_image_of_mem (fun e => (e.2,a.idx e.2 e.1 / k)) he,
          mem_product.mpr ⟨out,mem_singleton_self _⟩⟩))
    by_cases inn : a.idx v w / k = a.idx v u / k ∧ u ∈ inner a P (v,w)
    · have hL : (v,w) ∈ L := mem_filter.mpr ⟨mem_ball.mpr
        ⟨wm,wall_near (d := d) hk (near (u,v) he) (ap.ne hu) c inn.1⟩,hv⟩
      exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
        ⟨_,hL,mem_product.mpr ⟨inn.2,mem_singleton_self _⟩⟩))
    have q := partner_of_contact ap hu c out (fun e g => inn ⟨e,g⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨u,hu,mem_product.mpr
      ⟨mem_singleton_self _,mem_filter.mpr ⟨hv,q⟩⟩⟩)
  have h := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add os ins)) (le_refl _)))
  exact (Nat.mul_le_mul_left _ h).trans (cost_math hg size big bs ls rs)

end Lax331100Proofs.Direct
