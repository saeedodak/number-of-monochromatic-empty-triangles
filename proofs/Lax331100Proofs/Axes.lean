import Lax331100Proofs.Observations
import Lax331100Proofs.Marks
import Lax331100Proofs.Hull

namespace Lax331100Proofs.Direct
open Finset Lax331100.Geometry
variable {n : ℕ} {S : Sample n}

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure Axes (S : Sample n) where
  x : Fin n → ℝ
  y : Fin n → ℝ
  inj : Function.Injective x
  det : ∀ i j k, D S i j k =
    (x j - x i) * (y k - y i) - (y j - y i) * (x k - x i)

theorem axes_exist (S : Sample n) : Nonempty (Axes S) := by
  let bad (p : Fin n × Fin n) :=
    ((S.pt p.2).1 - (S.pt p.1).1) / ((S.pt p.1).2 - (S.pt p.2).2)
  obtain ⟨b,_,hmax⟩ := exists_max_image (insert 0 (univ.image bad)) id ⟨0,mem_insert_self _ _⟩
  let a := b + 1
  have ha : a ∉ univ.image bad := by
    intro m
    have e : a ≤ b := hmax a (mem_insert_of_mem m)
    unfold a at e
    linarith
  refine ⟨⟨fun i => (S.pt i).1 + a * (S.pt i).2,fun i => (S.pt i).2,?_,?_⟩⟩
  · intro i j h
    dsimp at h
    by_cases e : (S.pt i).2 = (S.pt j).2
    · exact S.distinct (Prod.ext (by rw [e] at h; linarith) e)
    · apply False.elim
      apply ha
      apply mem_image.mpr
      refine ⟨(i,j),mem_univ _,?_⟩
      exact (div_eq_iff (sub_ne_zero.mpr e)).mpr (by dsimp; linarith)
  · intro i j k
    unfold D orient
    ring

namespace Axes
variable (a : Axes S) {p q i j k : Fin n} {s t u : ℝ}

def rev : Axes S where
  x i := -a.x i
  y i := -a.y i
  inj _ _ h := a.inj (neg_injective h)
  det i j k := by rw [a.det]; ring

noncomputable def m (i j : Fin n) := (a.y j - a.y i) / (a.x j - a.x i)
noncomputable def b (i : Fin n) (s : ℝ) := a.y i - a.x i * s

theorem symm (i j : Fin n) : a.m i j = a.m j i := by
  unfold m
  rw [← neg_div_neg_eq,neg_sub,neg_sub]

theorem meet (i j : Fin n) : a.b i (a.m i j) = a.b j (a.m i j) := by
  by_cases e : i = j
  · rw [e]
  have h := div_mul_cancel₀ (a.y j - a.y i) (sub_ne_zero.mpr (a.inj.ne (Ne.symm e)))
  unfold b m
  linarith

theorem meet_iff (ne : i ≠ j) : a.b i s = a.b j s ↔ a.m i j = s := by
  constructor
  · intro h
    unfold b at h
    exact (div_eq_iff (sub_ne_zero.mpr (a.inj.ne ne.symm))).mpr (by linarith)
  · rintro rfl
    exact a.meet _ _

theorem rise (h : a.x i < a.x j) (l : s < t) :
    a.b i s - a.b j s < a.b i t - a.b j t := by
  unfold b
  linarith only [mul_pos (sub_pos.mpr h) (sub_pos.mpr l)]

theorem above (h : a.x i < a.x j) : s < a.m i j ↔ a.b i s < a.b j s := by
  rw [m,lt_div_iff₀ (sub_pos.mpr h)]
  unfold b
  constructor <;> intro e <;> linarith

theorem below (h : a.x i < a.x j) : a.m i j < s ↔ a.b j s < a.b i s := by
  rw [m,div_lt_iff₀ (sub_pos.mpr h)]
  unfold b
  constructor <;> intro e <;> linarith

theorem det_slope (i j k : Fin n) : D S i j k =
    (a.x j - a.x i) * (a.x k - a.x i) * (a.m i k - a.m i j) := by
  by_cases e : i = j
  · subst j; simp [a.det]
  by_cases f : i = k
  · subst k; simp [a.det]
  have hj := sub_ne_zero.mpr (a.inj.ne (Ne.symm e))
  have hk := sub_ne_zero.mpr (a.inj.ne (Ne.symm f))
  rw [a.det]
  unfold m
  field_simp

theorem m_inj (ij : i ≠ j) (ik : i ≠ k) (e : a.m i j = a.m i k) : j = k := by
  by_contra h
  apply S.gp i j k ij h ik.symm
  change D S i j k = 0
  rw [a.det_slope,e,sub_self,mul_zero]

theorem right (ij : a.x i < a.x j) (ik : a.x i < a.x k) :
    0 < D S i j k ↔ a.m i j < a.m i k := by
  rw [a.det_slope,mul_pos_iff_of_pos_left (mul_pos (sub_pos.mpr ij) (sub_pos.mpr ik)),
    sub_pos]

theorem left (ij : a.x j < a.x i) (ik : a.x k < a.x i) :
    0 < D S i j k ↔ a.m i j < a.m i k := by
  rw [a.det_slope,mul_pos_iff_of_pos_left (mul_pos_of_neg_of_neg
    (sub_neg.mpr ij) (sub_neg.mpr ik)),sub_pos]

theorem between {i j : Fin n} (l : s ≤ t) (r : t ≤ u)
    (h : a.b i s ≤ a.b j s) (g : a.b i u ≤ a.b j u) : a.b i t ≤ a.b j t := by
  rcases lt_trichotomy (a.x i) (a.x j) with lt | eq | gt
  · rcases r.eq_or_lt with e | e
    · rwa [e]
    · linarith only [a.rise lt e,g]
  · rw [a.inj eq]
  · rcases l.eq_or_lt with e | e
    · rwa [← e]
    · linarith only [a.rise gt e,h]

theorem triple (i j k : Fin n) (t : ℝ) :
    D S i j k = (a.x j - a.x i) * (a.b k t - a.b i t) -
      (a.b j t - a.b i t) * (a.x k - a.x i) := by
  rw [a.det]
  unfold b
  ring

theorem line_det (i j k : Fin n) : D S i j k =
    (a.x j - a.x i) * (a.b k (a.m i j) - a.b i (a.m i j)) := by
  rw [a.triple i j k (a.m i j),← a.meet,sub_self,zero_mul,sub_zero]

theorem x_inside {i j k z : Fin n}
    (h : Inside (S.pt i) (S.pt j) (S.pt k) (S.pt z)) :
    ∃ r s t : ℝ, 0 < r ∧ 0 < s ∧ 0 < t ∧ r+s+t = 1 ∧
      a.x z = r*a.x i+s*a.x j+t*a.x k := by
  have sum : D S i j k = D S j k z + D S k i z + D S i j z := by
    unfold D orient
    ring
  have nd := Audit.nondegenerate h
  change D S i j k ≠ 0 at nd
  have coord : D S i j k * a.x z =
      D S j k z * a.x i + D S k i z * a.x j + D S i j z * a.x k := by
    simp only [a.det]
    ring
  refine ⟨D S j k z / D S i j k,D S k i z / D S i j k,D S i j z / D S i j k,?_⟩
  have pos : 0 < D S j k z / D S i j k ∧ 0 < D S k i z / D S i j k ∧
      0 < D S i j z / D S i j k := by
    unfold D at *
    rcases h with ⟨x,y,w⟩ | ⟨x,y,w⟩
    · have hp : 0 < orient (S.pt i) (S.pt j) (S.pt k) := by linarith
      exact ⟨div_pos y hp,div_pos w hp,div_pos x hp⟩
    · have hp : orient (S.pt i) (S.pt j) (S.pt k) < 0 := by linarith
      exact ⟨div_pos_of_neg_of_neg y hp,div_pos_of_neg_of_neg w hp,div_pos_of_neg_of_neg x hp⟩
  refine ⟨pos.1,pos.2.1,pos.2.2,?_,?_⟩ <;> field_simp <;> linarith

end Axes
end Lax331100Proofs.Direct
