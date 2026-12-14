import Lax331100Proofs.Positions

namespace Lax331100Proofs.Direct
open Finset Lax331100.Geometry
variable {n : ℕ} {S : Sample n} {a : Axes S} {d : Split a}

noncomputable def ball {α : Type} (F : Finset α) (f : α → Loc) (p : Loc) (k : ℕ) :=
  F.filter fun i => f i ∈ square p k

theorem mem_ball {α : Type} {F : Finset α} {f : α → Loc} {p : Loc} {k} {i} :
    i ∈ ball F f p k ↔ i ∈ F ∧ Near p (f i) k := by
  simp only [ball,mem_filter,mem_square]

theorem ball_le {α : Type} {F : Finset α} {f : α → Loc} (inj : Set.InjOn f (↑F))
    (p : Loc) (k : ℕ) : (ball F f p k).card ≤ (2*k+1)^2 := by
  apply le_trans _ (area p k)
  apply card_le_card_of_injOn f
  · intro i hi
    exact (mem_filter.mp hi).2
  · intro i hi j hj
    exact inj (mem_filter.mp hi).1 (mem_filter.mp hj).1

-- The two weights let us use a large threshold for all events and a
-- small one for the events representing chosen boundary lines.
theorem maximal {α β : Type} [DecidableEq α] [DecidableEq β]
    (T : Finset α) (f : α → Loc) (U : Finset β) (g : β → Loc)
    (k : α → ℕ) (A B : ℕ) (inj : Set.InjOn f (↑T))
    (pos : ∀ i ∈ T, 0 < k i)
    (heavy : ∀ i ∈ T, A * (k i)^2 ≤ B * (ball U g (f i) (8*k i)).card) :
    A * T.card ≤ 1100 * B * U.card := by
  induction T using Finset.strongInductionOn generalizing U with
  | _ T ih =>
    by_cases ne : T.Nonempty
    · obtain ⟨i,hi,top⟩ := exists_max_image T k ne
      let F := ball T f (f i) (16*k i)
      let V := ball U g (f i) (8*k i)
      have fi : i ∈ F := mem_ball.mpr ⟨hi,Near.refl _ _⟩
      have ft : F ⊆ T := filter_subset _ _
      have vu : V ⊆ U := filter_subset _ _
      have sub : T \ F ⊂ T := ⟨sdiff_subset,fun t => (mem_sdiff.mp (t hi)).2 fi⟩
      have rest : A * (T \ F).card ≤ 1100 * B * (U \ V).card := by
        apply ih _ sub _ (fun _ x _ y => inj (mem_sdiff.mp x).1 (mem_sdiff.mp y).1)
          (fun _ x => pos _ (mem_sdiff.mp x).1)
        intro j hj
        obtain ⟨jt,out⟩ := mem_sdiff.mp hj
        apply (heavy _ jt).trans
        apply Nat.mul_le_mul_left
        apply card_le_card
        intro z hz
        obtain ⟨zu,jz⟩ := mem_ball.mp hz
        refine mem_ball.mpr ⟨mem_sdiff.mpr ⟨zu,?_⟩,jz⟩
        intro zv
        have iz := (mem_ball.mp zv).2
        have small := top _ jt
        exact out (mem_ball.mpr ⟨jt,(iz.trans jz.symm).mono (by omega)⟩)
      have localCost : A*F.card ≤ 1100*B*V.card := by
        have b : F.card ≤ 1100*(k i)^2 := by
          apply (ball_le inj _ _).trans
          have l := pos i hi
          calc
            _ ≤ (33*k i)^2 := Nat.pow_le_pow_left (by omega) _
            _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (by decide)
        calc
          _ ≤ A*(1100*(k i)^2) := Nat.mul_le_mul_left _ b
          _ = 1100*(A*(k i)^2) := by ring
          _ ≤ 1100*(B*V.card) := Nat.mul_le_mul_left _ (heavy i hi)
          _ = _ := by ring
      rw [← card_sdiff_add_card_eq_card ft,← card_sdiff_add_card_eq_card vu,
        mul_add,mul_add]
      exact Nat.add_le_add rest localCost
    · rw [not_nonempty_iff_eq_empty.mp ne,card_empty,mul_zero]
      exact Nat.zero_le _

abbrev Stamp (n : ℕ) := Fin n × ℕ
def stamps (n : ℕ) : Finset (Stamp n) := univ ×ˢ range (2*n)

theorem stamp_count : (stamps n).card = 2*n^2 := by
  rw [stamps,card_product,card_univ,Fintype.card_fin,card_range]
  ring

namespace Axes

theorem pick_exists (a : Axes S) (hn : 2 ≤ n) (i : Fin n) (j : ℕ) :
    ∃ w, i ≠ w ∧ a.idx i w = min j (n-2) := by
  have eq := index_image (x := a.m i) (U := others i)
    (fun _ x _ y u => a.m_inj (others_mem.mp x) (others_mem.mp y) u)
  have size : (others i).card = n - 1 := by simp [others,card_erase_of_mem]
  have h : min j (n-2) ∈ (others i).image (index (others i) (a.m i)) := by
    rw [eq,size,mem_range]
    omega
  obtain ⟨w,u,g⟩ := mem_image.mp h
  exact ⟨w,others_mem.mp u,g⟩

noncomputable def pick (a : Axes S) (hn : 2 ≤ n) (i : Fin n) (j : ℕ) :=
  Classical.choose (a.pick_exists hn i j)

end Axes

namespace Split
variable (d : Split a)
noncomputable def place (hn : 2 ≤ n) (v : Stamp n) : Loc :=
  d.atPair v.1 (a.pick hn v.1 v.2)

theorem place_near (hn : 2 ≤ n) {i j : Fin n} (ij : i ≠ j) {s r : ℕ}
    (l : a.idx i j ≤ s+r) (u : s ≤ a.idx i j+r) :
    Near (d.atPair i j) (d.place hn (i,s)) (r+1) := by
  have w : i ≠ a.pick hn i s ∧ a.idx i (a.pick hn i s) = min s (n-2) :=
    Classical.choose_spec (a.pick_exists hn i s)
  have b := a.idx_lt ij
  exact d.step ij w.1 (by rw [w.2]; omega) (by rw [w.2]; omega)

end Split

def GoodAt (d : Split a) (hn : 2 ≤ n) (M : Finset (Edge n)) (W J : ℕ) (p : Loc) :=
  ∀ k : ℕ, 0 < k →
    (ball (stamps n) (d.place hn) p (8*k)).card ≤ W*k^2 ∧
    J*(ball M d.pos p (8*k)).card ≤ k^2

-- Drop centers with a heavy neighborhood at even one scale.
theorem prune {α β : Type} [DecidableEq α] [DecidableEq β]
    {T : Finset α} {f : α → Loc} (U : Finset β) (g : β → Loc)
    (A B : ℕ) (inj : Set.InjOn f (↑T)) :
    ∃ L ⊆ T, A * L.card ≤ 1100*B*U.card ∧
      ∀ i ∈ T, i ∉ L → ∀ k : ℕ, 0 < k → B * (ball U g (f i) (8*k)).card ≤ A*k^2 := by
  classical
  let heavy (i : α) (k : ℕ) := 0 < k ∧ A*k^2 < B*(ball U g (f i) (8*k)).card
  let L := T.filter fun i => ∃ k, heavy i k
  have ex (i) : ∃ k, i ∈ L → heavy i k := by
    by_cases hi : i ∈ L
    · obtain ⟨k,hk⟩ := (mem_filter.mp hi).2
      exact ⟨k,fun _ => hk⟩
    · exact ⟨1,fun v => False.elim (hi v)⟩
  let k := fun i => Classical.choose (ex i)
  have hk (i) (hi : i ∈ L) : heavy i (k i) := Classical.choose_spec (ex i) hi
  refine ⟨L,filter_subset _ _,maximal L f U g k A B
    (fun _ hi _ hj => inj (mem_filter.mp hi).1 (mem_filter.mp hj).1)
    (fun i hi => (hk i hi).1) (fun i hi => (hk i hi).2.le),?_⟩
  intro i hi no l p
  exact le_of_not_gt (fun h => no (mem_filter.mpr ⟨hi,l,p,h⟩))

end Lax331100Proofs.Direct
