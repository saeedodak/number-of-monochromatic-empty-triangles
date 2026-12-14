import Lax331100Proofs.Selection
import Lax331100Proofs.ConvexSubset

namespace Lax331100Proofs.Direct
open Finset Lax331100.Geometry Lax331100.Hull Lax331100.Contacts
variable {n : ℕ} {S : Sample n} {a : Axes S} {d : Split a}

def Enough (E : ℕ) := ∀ n : ℕ, ∀ S : Sample n, ∀ U : Finset (Fin n), E ≤ U.card →
  ∃ T ⊆ U, Supported S T ∧ 1000000000000 ≤ T.card

theorem enough_exists : ∃ E, Enough E := Ramsey.convex_subset _ (by decide)

variable {X Y : Finset (Edge n)} {K E G : ℕ}

theorem cell_bound (ex : Enough E) (scale : K = 1000000000000*G)
    (last : ¬ Critical d X G K) (sub : Y ⊆ X)
    (near : ∀ i ∈ Y, ∀ j ∈ Y, Near (d.pos i) (d.pos j) K) : Y.card ≤ E^2 := by
  by_cases ne : Y.Nonempty
  · obtain ⟨i,hi⟩ := ne
    have le (b : Bool) : (tips Y b).card ≤ E := by
      by_contra! h
      obtain ⟨T,ts,ht,big⟩ := ex n S _ h.le
      have inc : Y ⊆ ball X d.pos (d.pos i) K :=
        fun j hj => mem_ball.mpr ⟨sub hj,near i hi j hj⟩
      apply last
      refine ⟨i,sub hi,b,T,ts.trans (tips_mono inc b),ht,?_⟩
      rw [scale,mul_comm]
      exact Nat.mul_le_mul_left _ big
    have box : Y ⊆ tips Y true ×ˢ tips Y false :=
      fun j hj => mem_product.mpr ⟨mem_image_of_mem (tip true) hj,mem_image_of_mem (tip false) hj⟩
    apply (card_le_card box).trans
    rw [card_product,sq]
    exact Nat.mul_le_mul (le true) (le false)
  · simp [not_nonempty_iff_eq_empty.mp ne]

theorem residue (ex : Enough E) (scale : K = 1000000000000*G) (hk : 0 < K)
    (last : ¬ Critical d X G K) : X.card ≤ (n/K+1)^2 * E^2 := by
  let grid := range (n/K+1) ×ˢ range (n/K+1)
  let cell (q : Loc) := X.filter fun i => (d.pos i).1 / K = q.1 ∧ (d.pos i).2 / K = q.2
  have sub : X ⊆ grid.biUnion cell := by
    intro i hi
    have x : (d.pos i).1 ≤ n := a.under_size d.A _ _
    have y : (d.pos i).2 ≤ n := a.under_size d.B _ _
    exact mem_biUnion.mpr ⟨((d.pos i).1 / K,(d.pos i).2 / K),mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right x)),
       mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right y))⟩,mem_filter.mpr ⟨hi,rfl,rfl⟩⟩
  apply (card_le_card sub).trans
  apply (union_est grid cell (E^2) ?_).trans (by simp [grid,sq])
  intro q _
  apply cell_bound ex scale last (filter_subset _ _)
  intro i hi j hj
  obtain ⟨_,x,y⟩ := mem_filter.mp hi
  obtain ⟨_,u,v⟩ := mem_filter.mp hj
  exact ⟨(band_close hk (x.trans u.symm)).1,(band_close hk (x.trans u.symm)).2,
    band_close hk (y.trans v.symm)⟩

end Lax331100Proofs.Direct
