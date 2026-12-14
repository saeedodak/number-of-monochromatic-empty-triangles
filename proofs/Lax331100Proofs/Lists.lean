import Lax331100.Lists
import Lax331100Proofs.Reduction

namespace Lax331100Proofs.Lists
open Finset Lax331100.Geometry Lax331100.Model Lax331100.Lists
open Lax331100.Counting Lax331100.Reduction Lax331100.Observations

variable {n R H : ℕ} {S : Sample n} (h : GridLists S R H)

def base (i : Pair n) : Pair n := (i.2,h.tip i)

def codes (i : Pair n) : Finset (Code n) :=
  {h.tag i} ×ˢ h.first i ×ˢ {i.2} ×ˢ h.last i

def space (q : ℕ) : Finset (Code n) :=
  {q} ×ˢ h.labels q ×ˢ h.labels q ×ˢ h.labels q

theorem rich {i : Pair n} (hi : i ∈ h.inc) : h.L^2 ≤ (codes h i).card := by
  simp [codes,sq]
  exact Nat.mul_le_mul (h.rich i hi).1 (h.rich i hi).2

theorem budget : H * (∑ q ∈ h.tags, (h.labels q).card ^ 3) ≤ n^2 * h.L^2 := by
  have b : ∑ q ∈ h.tags, (h.labels q).card ^ 3 ≤ h.tags.card * (h.W*h.L)^3 := by
    calc
      _ ≤ ∑ _q ∈ h.tags, (h.W*h.L)^3 :=
        sum_le_sum (fun q hq => Nat.pow_le_pow_left (h.width q hq) 3)
      _ = _ := sum_const_nat (fun _ _ => rfl)
  calc
    _ ≤ H * (h.tags.card * (h.W*h.L)^3) := Nat.mul_le_mul_left _ b
    _ = H * h.W^3 * h.L * (h.tags.card * h.L^2) := by ring
    _ ≤ H * h.W^3 * h.L * (h.C * n^2) := Nat.mul_le_mul_left _ h.count
    _ = n^2 * h.L * (H*h.C*h.W^3) := by ring
    _ ≤ n^2 * h.L * h.L := Nat.mul_le_mul_left _ h.large
    _ = _ := by ring

theorem read_code {i : Pair n} {c : Code n} (hi : i ∈ h.inc) (hc : c ∈ codes h i) :
    h.tag i = c.1 ∧ i.2 = c.2.2.1 ∧
    Lax331100.Recovery.Record S c.2.1 c.2.2.1 c.2.2.2 i.1 (h.tip i) ∧
    c.1 ∈ h.tags ∧ c.2.1 ∈ h.labels c.1 ∧ c.2.2.1 ∈ h.labels c.1 ∧
    c.2.2.2 ∈ h.labels c.1 := by
  rcases c with ⟨q,x,y,z⟩
  simp only [codes,mem_product,mem_singleton] at hc
  obtain ⟨rfl,hx,rfl,hz⟩ := hc
  obtain ⟨a,b,c,d⟩ := h.fit _ hi
  exact ⟨rfl,rfl,h.records i hi x hx z hz,a,b hx,c,d hz⟩

def grouped (b : Pair n) := (h.inc.filter (fun i => base h i = b)).biUnion (codes h)

def allRecords : Records S (h.inc.image (base h)) where
  cells := h.tags
  labels := h.labels
  codes := grouped h
  fit := by
    intro b _ c hc
    obtain ⟨i,hi,ci⟩ := mem_biUnion.mp hc
    exact (read_code h (mem_filter.mp hi).1 ci).2.2.2
  y := by
    intro b _ c hc
    obtain ⟨i,hi,ci⟩ := mem_biUnion.mp hc
    obtain ⟨_,rfl⟩ := mem_filter.mp hi
    exact (read_code h (mem_filter.mp hi).1 ci).2.1
  record := by
    intro b _ c hc
    obtain ⟨i,hi,ci⟩ := mem_biUnion.mp hc
    obtain ⟨_,rfl⟩ := mem_filter.mp hi
    exact ⟨i.1,(read_code h (mem_filter.mp hi).1 ci).2.2.1⟩
  m := h.L^2
  pos := pow_pos h.pos _
  rich := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    apply (rich h hi).trans
    apply card_le_card
    intro c hc
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩,hc⟩

def Partner (i j : Pair n) : Prop :=
  j ∈ h.inc ∧ i ≠ j ∧ h.tag i = h.tag j ∧ i.2 = j.2 ∧ h.tip i = h.tip j

noncomputable def lonely : Finset (Pair n) := by
  classical
  exact h.inc.filter (fun i => ¬ ∃ j, Partner h i j)

theorem disjoint : (↑(lonely h) : Set (Pair n)).PairwiseDisjoint (codes h) := by
  classical
  intro i hi j hj ne
  obtain ⟨hi,alone⟩ := mem_filter.mp hi
  have hj' := (mem_filter.mp hj).1
  apply disjoint_left.mpr
  intro c hc hc'
  obtain ⟨ta,ya,ra,_⟩ := read_code h hi hc
  obtain ⟨tb,yb,rb,_⟩ := read_code h hj' hc'
  exact alone ⟨j,hj',ne,ta.trans tb.symm,ya.trans yb.symm,Chart.unique S ra rb⟩

theorem few_singletons : H * (lonely h).card ≤ n^2 := by
  classical
  have sub : (lonely h).biUnion (codes h) ⊆ h.tags.biUnion (space h) := by
    intro c hc
    obtain ⟨i,hi,hc⟩ := mem_biUnion.mp hc
    obtain ⟨_,_,_,a,b,d,f⟩ := read_code h (mem_filter.mp hi).1 hc
    exact mem_biUnion.mpr ⟨c.1,a,mem_product.mpr ⟨mem_singleton.mpr rfl,
      mem_product.mpr ⟨b,mem_product.mpr ⟨d,f⟩⟩⟩⟩
  have bound : (lonely h).card * h.L^2 ≤ ∑ q ∈ h.tags, (h.labels q).card ^ 3 := by
    calc
      _ = ∑ _i ∈ lonely h, h.L^2 := (sum_const_nat (fun _ _ => rfl)).symm
      _ ≤ ∑ i ∈ lonely h, (codes h i).card :=
        sum_le_sum (fun _ hi => rich h (mem_filter.mp hi).1)
      _ = ((lonely h).biUnion (codes h)).card := (card_biUnion (disjoint h)).symm
      _ ≤ (h.tags.biUnion (space h)).card := card_le_card sub
      _ ≤ ∑ q ∈ h.tags, (space h q).card := card_biUnion_le
      _ = _ := by
        apply sum_congr rfl
        intro q _
        simp [space]
        ring
  apply Nat.le_of_mul_le_mul_right _ (pow_pos h.pos 2)
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ bound).trans (budget h)

theorem empty {i : Pair n} (hi : i ∈ h.inc) :
    D S i.2 (h.tip i) i.1 ≠ 0 ∧
      ∀ a, ¬ Lax331100.Recovery.interior S i.2 (h.tip i) i.1 a := by
  obtain ⟨a,b⟩ := h.rich i hi
  obtain ⟨x,hx⟩ := card_pos.mp (h.pos.trans_le a)
  obtain ⟨z,hz⟩ := card_pos.mp (h.pos.trans_le b)
  have recd := h.records i hi x hx z hz
  constructor
  · unfold D
    rw [← cyc (S.pt i.1) (S.pt i.2) (S.pt (h.tip i))]
    rcases recd.tip with ⟨u,_⟩ | ⟨u,_⟩
    · exact u.ne'
    · exact u.ne
  · intro j hj
    exact recd.emptyLeft j (rotateInside (rotateInside hj))

def repeated {i j : Pair n} (hi : i ∈ h.inc) (p : Partner h i j) :
    Repeated S i.1 i.2 (h.tip i) where
  other := j.1
  diff := fun e => p.2.1 (Prod.ext e p.2.2.2.1)
  mixed := h.mixed i hi
  nd := (empty h hi).1
  above := h.sameSide i hi j p.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  empty1 := (empty h hi).2
  empty2 := by
    rw [p.2.2.2.1,p.2.2.2.2]
    exact (empty h p.1).2
  clean := h.clean i hi j p.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2

/--
---
conclusion: Lax331100.Lists.retain
---
The two outside choices give at least $L^2$ codes for each singleton.
Their disjointness and the cell budget bound the loss by $n^2/H$.
Every remaining observation has a partner on the correct side.
-/
theorem retain (h : GridLists S R H) (size : 2*R ≤ H) : Nonempty (Batch S (2*R) H) := by
  classical
  let I := h.inc \ lonely h
  have sub : lonely h ⊆ h.inc := filter_subset _ _
  have split : I.card + (lonely h).card = h.inc.card := card_sdiff_add_card_eq_card sub
  have cost := (Nat.mul_le_mul_right (lonely h).card size).trans (few_singletons h)
  have dense : n^2 ≤ 2*R*I.card := by
    have d := h.dense
    rw [← split, mul_add] at d
    rw [mul_assoc] at cost ⊢
    omega
  refine ⟨⟨I,h.inc.image (base h),dense,fun i hi => h.split i (mem_sdiff.mp hi).1,
    h.x_unique,h.off_axis,allRecords h,budget h,?_⟩⟩
  intro i hi
  obtain ⟨hi,notAlone⟩ := mem_sdiff.mp hi
  have ex : ∃ j, Partner h i j := Classical.byContradiction
    (fun no => notAlone (mem_filter.mpr ⟨hi,no⟩))
  obtain ⟨j,p⟩ := ex
  exact ⟨h.tip i,mem_image.mpr ⟨i,hi,rfl⟩,⟨repeated h hi p⟩⟩

theorem produce (lists : FindLists) : Produce := by
  obtain ⟨R,r,get⟩ := lists
  refine ⟨2*R,by omega,?_⟩
  intro J j
  obtain ⟨K,N,k,make⟩ := get (J+2*R) (by omega)
  refine ⟨K,N,k,?_⟩
  intro m hm S low few
  obtain ⟨Q,same,⟨rows⟩⟩ := make m hm S low few
  obtain ⟨data⟩ := retain rows (by omega)
  exact ⟨Q,same,⟨⟨data.pairs,data.bases,data.dense,data.split,data.x_unique,data.off_axis,
    data.data,(Nat.mul_le_mul_right _ (by omega : J ≤ J+2*R)).trans data.budget,data.repeated⟩⟩⟩

/--
---
conclusion: Lax331100.Lists.main_conditional
---
Conditional on the construction of lists and the processing of contacts,
deduce both lower bounds with a shared constant.
-/
theorem main_conditional (lists : FindLists) (process : Processing) : JointBound :=
  Reduction.joint_conditional (produce lists) process

end Lax331100Proofs.Lists
