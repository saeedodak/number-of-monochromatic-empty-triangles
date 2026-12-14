import Lax331100Proofs.LocalCost

namespace Lax331100Proofs.Direct
open Finset Lax331100.Geometry Lax331100.Hull Lax331100.Contacts
variable {n : ℕ} {S : Sample n} {a : Axes S} {d : Split a}
variable {X Y : Finset (Edge n)} {k G : ℕ} {p : Loc} {P : Finset (Fin n)}
  {e f : Edge n} {b : Bool}

def tip (b : Bool) (e : Edge n) : Fin n := if b then e.1 else e.2
def face (b : Bool) (e : Edge n) : Edge n := (tip b e,tip (!b) e)
def tips (X : Finset (Edge n)) (b : Bool) := X.image (tip b)

theorem face_inj (b : Bool) : Function.Injective (face (n := n) b) := by
  rintro ⟨i,j⟩ ⟨u,v⟩ eq
  cases b <;> simp [face,tip] at eq ⊢ <;> tauto

theorem pos_tip (d : Split a) (b : Bool) (e : Edge n) :
    d.atPair (tip b e) (tip (!b) e) = d.pos e := by
  cases b
  · exact d.swap _ _
  · rfl

theorem across (d : Split a) (he : e ∈ d.A ×ˢ d.B) (hf : f ∈ d.A ×ˢ d.B) (b : Bool) :
    tip b e ≠ tip (!b) f := by
  obtain ⟨i,j⟩ := mem_product.mp he
  obtain ⟨u,v⟩ := mem_product.mp hf
  cases b
  · exact fun eq => (d.sep _ u _ j).ne (congrArg a.x (Eq.symm eq))
  · exact fun eq => (d.sep _ i _ v).ne (congrArg a.x eq)

theorem apart_tips (d : Split a) (sub : X ⊆ d.A ×ˢ d.B)
    (pX : P ⊆ tips X b) (he : e ∈ X) : Apart a (tip (!b) e) P := by
  obtain ⟨i,j⟩ := mem_product.mp (sub he)
  cases b
  · left
    intro z hz
    obtain ⟨f,hf,rfl⟩ := mem_image.mp (pX hz)
    exact d.sep _ i _ (mem_product.mp (sub hf)).2
  · right
    intro z hz
    obtain ⟨f,hf,rfl⟩ := mem_image.mp (pX hz)
    exact d.sep _ (mem_product.mp (sub hf)).1 _ j

theorem tips_mono (sub : X ⊆ Y) (b : Bool) : tips X b ⊆ tips Y b := image_mono _ sub

def Critical (d : Split a) (X : Finset (Edge n)) (G k : ℕ) :=
  ∃ e ∈ X, ∃ b : Bool, ∃ P ⊆ tips (ball X d.pos (d.pos e) k) b,
    Supported S P ∧ k ≤ G*P.card

theorem Critical.mono (h : Critical d X G k) (sub : X ⊆ Y) : Critical d Y G k := by
  obtain ⟨e,he,b,P,sp,s,t⟩ := h
  exact ⟨e,sub he,b,P,sp.trans (tips_mono (filter_subset_filter _ sub) b),s,t⟩

noncomputable def removeSet (d : Split a) (X : Finset (Edge n)) (p : Loc) (k : ℕ)
    (b : Bool) (P : Finset (Fin n)) :=
  (ball X d.pos p (3*k)).filter fun e => tip b e ∈ P

theorem removed {f : Edge n} :
    f ∈ removeSet d X p k b P ↔ (f ∈ X ∧ Near p (d.pos f) (3*k)) ∧ tip b f ∈ P := by
  simp only [removeSet,mem_filter,ball,mem_square]

theorem remove_subset : removeSet d X p k b P ⊆ X :=
  fun _ h => (removed.mp h).1.1

theorem cut_cost {H : ℕ} (D : Duo d H) (sub : X ⊆ D.E)
    (hn : 2 ≤ n) (hk : 0 < k) (kn : k ≤ n) (hg : 1000000 ≤ G)
    (good : GoodAt d hn D.M 1000000 (1000000*G) p)
    (pX : P ⊆ tips (ball X d.pos p k) b)
    (hp : Supported S P) (size : 1000000000000 ≤ P.card) (big : k ≤ G*P.card)
    (small : ∀ T ⊆ tips (ball X d.pos p (3*k)) (!b), Supported S T → G*T.card ≤ 3*k) :
    2048*(removeSet d X p k b P).card ≤ k*P.card := by
  rw [← card_image_iff.mpr (face_inj b).injOn]
  apply local_cost hn hk kn hg good hp size big
  · intro j hj
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hj
    change Near p (d.atPair (tip b f) (tip (!b) f)) (3*k)
    rw [pos_tip]
    exact (removed.mp hf).1.2
  · intro j hj
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hj
    exact (removed.mp hf).2
  · intro j hj
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hj
    exact apart_tips d (sub.trans D.pairs) (pX.trans (tips_mono (filter_subset _ _) b))
      (show f ∈ X from (removed.mp hf).1.1)
  · intro j hj
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hj
    have m := sub (removed.mp hf).1.1
    cases b
    · exact D.right f m
    · exact D.left f m
  · intro T t ht
    apply small T _ ht
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (t hz)
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨f,(mem_filter.mp hf).1,rfl⟩

end Lax331100Proofs.Direct
