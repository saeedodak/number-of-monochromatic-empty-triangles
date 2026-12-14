import Lax331100.Meetings
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Lax331100Proofs
open Finset Lax331100.Geometry Lax331100.Meetings

variable {n : ℕ} (S : Sample n) {A B : Finset (Fin n)}

theorem meet_height {i j : Fin n} (hi : (S.pt i).1 < 0) (hj : 0 < (S.pt j).1) :
    height S j (crossing S i j) = height S i (crossing S i j) := by
  have a := hi.ne
  have b := hj.ne'
  have c := (sub_pos.mpr (hi.trans hj)).ne'
  unfold height crossing
  field_simp
  ring

theorem rank_lt_size {F : Finset (Fin n)} {i : Fin n} {z t : ℝ}
    (hi : i ∈ F) (e : height S i z = t) : rank S F z t < F.card := by
  classical
  apply card_lt_card
  refine ⟨filter_subset _ _,fun h => ?_⟩
  exact e.not_lt (mem_filter.mp (h hi)).2

-- The old lower set plus the old line itself lies in the new lower set.
theorem rank_strict {F : Finset (Fin n)} {i : Fin n} {z t w u : ℝ}
    (hi : i ∈ F) (e : height S i z = t)
    (step : ∀ k ∈ F, height S k z ≤ t → height S k w < u) :
    rank S F z t < rank S F w u := by
  classical
  apply card_lt_card
  constructor
  · intro k hk
    obtain ⟨h,a⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨h,step _ h a.le⟩
  · intro hh
    exact e.not_lt (mem_filter.mp (hh (mem_filter.mpr ⟨hi,step i hi e.le⟩))).2

theorem not_later (ha : ∀ i ∈ A, (S.pt i).1 < 0) (hb : ∀ j ∈ B, 0 < (S.pt j).1)
    {j k : Fin n} {z t w u : ℝ} (hj : j ∈ B) (hk : k ∈ A)
    (e : height S j z = t) (f : height S k w = u)
    (r : rank S A z t = rank S A w u) (s : rank S B z t = rank S B w u)
    (h : z < w) : False := by
  rcases le_total t u with htu | hut
  · apply s.not_lt
    apply rank_strict S hj e
    intro l hl lo
    exact lt_of_lt_of_le (div_lt_div_of_pos_right (sub_lt_sub_left h _) (hb l hl))
      (lo.trans htu)
  · apply r.symm.not_lt
    apply rank_strict S hk f
    intro l hl lo
    exact lt_of_lt_of_le (div_lt_div_of_neg_of_lt (ha l hl) (sub_lt_sub_left h _))
      (lo.trans hut)

theorem no_third {i j k : Fin n} {z t : ℝ} (hi : (S.pt i).1 ≠ 0)
    (hj : (S.pt j).1 ≠ 0) (hk : (S.pt k).1 ≠ 0)
    (ij : i ≠ j) (jk : j ≠ k)
    (a : height S i z = t) (b : height S j z = t) (c : height S k z = t) : i = k := by
  by_contra ik
  apply S.gp i j k ij jk (Ne.symm ik)
  have eq (m : Fin n) (hm : (S.pt m).1 ≠ 0) (he : height S m z = t) :
      (S.pt m).2 = t * (S.pt m).1 + z := sub_eq_iff_eq_add.mp ((div_eq_iff hm).mp he)
  unfold orient
  rw [eq i hi a,eq j hj b,eq k hk c]
  ring

theorem rank_injective (ha : ∀ i ∈ A, (S.pt i).1 < 0) (hb : ∀ j ∈ B, 0 < (S.pt j).1) :
    Set.InjOn (position S A B) (↑(A ×ˢ B)) := by
  rintro ⟨i,j⟩ hij ⟨k,l⟩ hkl he
  obtain ⟨ia,jb⟩ := mem_product.mp hij
  obtain ⟨ka,lb⟩ := mem_product.mp hkl
  let z := crossing S i j
  let w := crossing S k l
  let t := height S i z
  let u := height S k w
  have e : height S j z = t := meet_height S (ha _ ia) (hb _ jb)
  have f : height S l w = u := meet_height S (ha _ ka) (hb _ lb)
  have r : rank S A z t = rank S A w u := congrArg Prod.fst he
  have s : rank S B z t = rank S B w u := congrArg Prod.snd he
  have zw : z = w := le_antisymm
    (le_of_not_gt (not_later S ha hb lb ia f (show height S i z = t from rfl) r.symm s.symm))
    (le_of_not_gt (not_later S ha hb jb ka e (show height S k w = u from rfl) r s))
  have g : height S k z = u := by rw [zw]
  rw [← zw] at r f
  have tu : t = u := by
    rcases lt_trichotomy t u with h | h | h
    · exact False.elim (r.not_lt (rank_strict S ia rfl (fun _ _ a => a.trans_lt h)))
    · exact h
    · exact False.elim (r.symm.not_lt (rank_strict S ka g (fun _ _ a => a.trans_lt h)))
  rw [← tu] at g f
  have diff {a b} (aa : a ∈ A) (bb : b ∈ B) : a ≠ b :=
    fun eq => (ha _ aa).not_ge (eq.symm ▸ (hb _ bb).le)
  exact Prod.ext
    (no_third S (ha _ ia).ne (hb _ jb).ne' (ha _ ka).ne (diff ia jb) (diff ka jb).symm rfl e g)
    (no_third S (hb _ jb).ne' (ha _ ia).ne (hb _ lb).ne' (diff ia jb).symm (diff ia lb) e rfl f)

/--
---
conclusion: Lax331100.Meetings.rank_grid
---
Compare the two heights at successive abscissae. One of the two lower
sets must strictly grow in the appropriate direction. General position
then gives injectivity, and the two finite rectangles have equal size.
-/
theorem rank_grid (A B : Finset (Fin n)) (ha : ∀ i ∈ A, (S.pt i).1 < 0)
    (hb : ∀ j ∈ B, 0 < (S.pt j).1) :
    Set.BijOn (position S A B) (↑(A ×ˢ B)) (↑(range A.card ×ˢ range B.card)) := by
  have inj := rank_injective S ha hb
  have maps : Set.MapsTo (position S A B) (↑(A ×ˢ B)) (↑(range A.card ×ˢ range B.card)) := by
    rintro ⟨i,j⟩ h
    obtain ⟨ia,jb⟩ := mem_product.mp h
    exact mem_product.mpr ⟨mem_range.mpr (rank_lt_size S ia rfl),
      mem_range.mpr (rank_lt_size S jb (meet_height S (ha i ia) (hb j jb)))⟩
  have all : (A ×ˢ B).image (position S A B) = range A.card ×ˢ range B.card := by
    apply eq_of_subset_of_card_le
    · intro a ha'
      obtain ⟨v,hv,rfl⟩ := mem_image.mp ha'
      exact maps hv
    · rw [card_image_iff.mpr inj,card_product,card_product,card_range,card_range]
  refine ⟨maps,inj,?_⟩
  intro a ha'
  rw [← all] at ha'
  exact mem_image.mp ha'

end Lax331100Proofs
