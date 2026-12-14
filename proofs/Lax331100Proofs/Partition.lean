import Lax331100Proofs.Coverage

namespace Lax331100Proofs.Direct
open Finset Lax331100.Geometry Lax331100.Contacts
variable {n : ℕ} {S : Sample n} {a : Axes S}

noncomputable def index (U : Finset (Fin n)) (x : Fin n → ℝ) (i : Fin n) : ℕ := by
  classical
  exact (U.filter fun j => x j < x i).card

theorem index_lt {U : Finset (Fin n)} {x : Fin n → ℝ} {i j : Fin n}
    (hi : i ∈ U) (l : x i < x j) : index U x i < index U x j := by
  classical
  apply card_lt_card
  constructor
  · intro k hk
    obtain ⟨m,r⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨m,r.trans l⟩
  · intro sub
    exact lt_irrefl _ (mem_filter.mp (sub (mem_filter.mpr ⟨hi,l⟩))).2

theorem index_bound {U : Finset (Fin n)} (x : Fin n → ℝ) {i : Fin n} (hi : i ∈ U) :
    index U x i < U.card := by
  classical
  exact card_lt_card ⟨filter_subset _ _,fun h => lt_irrefl _ (mem_filter.mp (h hi)).2⟩

theorem index_inj {U : Finset (Fin n)} {x : Fin n → ℝ}
    (inj : Set.InjOn x (↑U)) : Set.InjOn (index U x) (↑U) := by
  intro i hi j hj e
  apply inj hi hj
  exact le_antisymm (le_of_not_gt fun l => e.symm.not_lt (index_lt hj l))
    (le_of_not_gt fun l => e.not_lt (index_lt hi l))

theorem index_image {U : Finset (Fin n)} {x : Fin n → ℝ} (inj : Set.InjOn x (↑U)) :
    U.image (index U x) = range U.card := by
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (index_bound _ hi)
  · rw [card_range,card_image_iff.mpr (index_inj inj)]

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Split (a : Axes S) where
  A : Finset (Fin n)
  B : Finset (Fin n)
  sep : ∀ i ∈ A, ∀ j ∈ B, a.x i < a.x j
  all : ∀ i, i ∈ A ∨ i ∈ B
  manyA : n ≤ 3*A.card
  manyB : n ≤ 3*B.card

theorem split_exists (a : Axes S) (hn : 3 ≤ n) : Nonempty (Split a) := by
  classical
  let f := index univ a.x
  let A := univ.filter fun i => f i < n/2
  have eq : A.image f = range (n/2) := by
    ext k
    constructor
    · intro e
      obtain ⟨i,hi,rfl⟩ := mem_image.mp e
      exact mem_range.mpr (mem_filter.mp hi).2
    · intro hk
      have l := mem_range.mp hk
      have m : k ∈ univ.image f := by
        unfold f
        rw [index_image a.inj.injOn,card_univ,Fintype.card_fin]
        exact mem_range.mpr (by omega)
      obtain ⟨i,hi,rfl⟩ := mem_image.mp m
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,l⟩,rfl⟩
  have ca : A.card = n/2 := by
    have e : Set.InjOn f (↑A) := fun i _ j _ h =>
      index_inj (U := univ) a.inj.injOn (mem_univ i) (mem_univ j) h
    rw [← card_image_iff.mpr e,eq,card_range]
  have cb := card_sdiff_add_card_eq_card (subset_univ A)
  rw [card_univ,Fintype.card_fin] at cb
  refine ⟨⟨A,univ \ A,?_,?_,by omega,by omega⟩⟩
  · intro i hi j hj
    have l := (mem_filter.mp hi).2
    have b := (mem_sdiff.mp hj).2
    have q : ¬ f j < n/2 := fun k => b (mem_filter.mpr ⟨mem_univ _,k⟩)
    rcases lt_trichotomy (a.x i) (a.x j) with z | z | z
    · exact z
    · rw [a.inj z] at l; contradiction
    · exact False.elim (q ((index_lt (mem_univ j) z).trans l))
  · intro i
    by_cases h : i ∈ A
    · exact .inl h
    · exact .inr (mem_sdiff.mpr ⟨mem_univ _,h⟩)

namespace Split
variable (d : Split a)

def rev : Split a.rev :=
  ⟨d.B,d.A,fun i hi j hj => neg_lt_neg (d.sep j hj i hi),
    fun i => (d.all i).symm,d.manyB,d.manyA⟩

theorem disj {i : Fin n} (h : i ∈ d.A) : i ∉ d.B := fun g => lt_irrefl _ (d.sep _ h _ g)

theorem closed (U : Finset (Fin n)) (down : ∀ i ∈ U, ∀ j, a.x j ≤ a.x i → j ∈ U) :
    S.ClosedUnderTriangles U := by
  intro i j k l hi hj hk h
  obtain ⟨r,s,t,hr,hs,ht,sum,val⟩ := a.x_inside h
  by_contra v
  have g (b) (hb : b ∈ U) : a.x b < a.x l :=
    lt_of_not_ge (fun e => v (down b hb l e))
  linarith only [val,congrArg (fun z => z * a.x l) sum,
    mul_pos hr (sub_pos.mpr (g _ hi)),mul_pos hs (sub_pos.mpr (g _ hj)),
    mul_pos ht (sub_pos.mpr (g _ hk))]

noncomputable def group (m : ℕ) (i : Fin n) := index d.B a.x i / m
noncomputable def block (m q : ℕ) := d.B.filter fun i => d.group m i = q
noncomputable def pref (m q : ℕ) := d.A ∪ (d.B.filter fun i => d.group m i < q)

theorem pref_closed (m q : ℕ) : S.ClosedUnderTriangles (d.pref m q) := by
  apply closed (a := a)
  intro i hi j hj
  rcases d.all j with aj | bj
  · exact mem_union_left _ aj
  rcases mem_union.mp hi with ai | bi
  · exact False.elim ((d.sep _ ai _ bj).not_ge hj)
  obtain ⟨_,l⟩ := mem_filter.mp bi
  apply mem_union_right
  apply mem_filter.mpr
  rcases hj.eq_or_lt with e | e
  · rw [a.inj e] at bj ⊢
    exact ⟨bj,l⟩
  · exact ⟨bj,lt_of_le_of_lt (Nat.div_le_div_right (index_lt bj e).le) l⟩

noncomputable def zone (m q : ℕ) : Zone a where
  A := d.A
  T := d.block m q
  U := d.pref m (q+1)
  apart i hi j hj := d.sep i hi j (mem_filter.mp hj).1
  sub _ h := mem_union_left _ h
  inc i h := mem_union_right _ (mem_filter.mpr
    ⟨(mem_filter.mp h).1, Nat.lt_succ_of_le (mem_filter.mp h).2.le⟩)
  closed := d.pref_closed _ _
  prior := by
    have e : d.pref m (q+1) \ d.block m q = d.pref m q := by
      ext i
      simp only [pref,block,mem_sdiff,mem_union,mem_filter]
      by_cases h : i ∈ d.A
      · simp [h,d.disj h]
      · have b := (d.all i).resolve_left h
        simp only [h,b,false_or,true_and]
        omega
    rw [e]
    intro i j k l hi hj hk t
    exact d.pref_closed m q hi hj hk t

theorem block_size {m : ℕ} (hm : 0 < m) (q : ℕ) : (d.block m q).card ≤ m := by
  apply le_trans _ (card_range m).le
  apply card_le_card_of_injOn (fun i => index d.B a.x i % m)
  · intro i _
    exact mem_range.mpr (Nat.mod_lt _ hm)
  · intro i hi j hj e
    obtain ⟨ib,gi⟩ := mem_filter.mp hi
    obtain ⟨jb,gj⟩ := mem_filter.mp hj
    apply index_inj a.inj.injOn ib jb
    have e1 := Nat.div_add_mod (index d.B a.x i) m
    have e2 := Nat.div_add_mod (index d.B a.x j) m
    unfold group at gi gj
    dsimp only at e
    rw [gi,e] at e1
    rw [gj] at e2
    exact e1.symm.trans e2

end Split
end Lax331100Proofs.Direct
