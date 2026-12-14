import Lax331100Proofs.Loss

namespace Lax331100Proofs.Direct.Zone
open Finset Lax331100.Geometry Lax331100.Contacts
variable {n : ℕ} {S : Sample n} {a : Axes S} (Z : Zone a)

noncomputable def bins : Finset (Fin n × ℕ) :=
  Z.T.biUnion fun i => {i} ×ˢ range ((Z.cuts i).card + 1)

theorem bins_bound : Z.bins.card ≤ Z.T.card^2 + n + 2*S.sides.card := by
  classical
  have cuts_le (i) : (Z.cuts i).card + 1 ≤ Z.T.card + 1 + degree S i := by
    let N := univ.filter fun p => (i,p) ∈ arcs S
    have le : N.card ≤ degree S i := by
      apply card_le_card_of_injOn (fun p => (i,p))
      · intro p hp
        exact mem_filter.mpr ⟨(mem_filter.mp hp).2,rfl⟩
      · intro _ _ _ _ e
        exact congrArg Prod.snd e
    have u : (Z.cuts i).card ≤ Z.T.card + N.card := card_union_le _ _
    omega
  have deg : ∑ i ∈ Z.T, degree S i ≤ 2*S.sides.card := by
    unfold degree
    rw [sum_card_fiberwise_eq_card_filter (arcs S) Z.T Prod.fst]
    exact (card_filter_le _ _).trans (estimate_arcs S)
  have un : Z.T.card ≤ n := by simpa using card_le_univ Z.T
  apply card_biUnion_le.trans
  simp only [card_product,card_singleton,card_range,one_mul]
  apply (sum_le_sum (s := Z.T) (fun i _ => cuts_le i)).trans
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_add,mul_one,sq]
  omega

theorem in_bins (i : Fin n) (hi : i ∈ Z.T) (s : ℝ) : (i,Z.bin i s) ∈ Z.bins := by
  classical
  exact mem_biUnion.mpr ⟨i,hi,mem_product.mpr ⟨mem_singleton.mpr rfl,mem_range.mpr
    (Nat.lt_succ_of_le (card_filter_le _ _))⟩⟩

noncomputable def firsts (key : Step n → Fin n × ℕ) : Finset (Step n) := by
  classical
  exact univ.filter (Z.FirstAt key)

theorem firsts_le (key : Step n → Fin n × ℕ)
    (eq : ∀ {e f}, Z.Pass e → Z.Pass f → key e = key f → Z.lower e = Z.lower f)
    (mem : ∀ e, Z.Pass e → key e ∈ Z.bins) :
    (Z.firsts key).card ≤ Z.bins.card := by
  classical
  apply card_le_card_of_injOn key
  · intro e he
    exact mem e (mem_filter.mp he).2.1
  · intro e he f hf g
    obtain ⟨h,no⟩ := (mem_filter.mp he).2
    obtain ⟨k,no'⟩ := (mem_filter.mp hf).2
    have t : lo a e = lo a f := le_antisymm (le_of_not_gt fun l => no ⟨f,⟨k,l⟩,g.symm⟩)
      (le_of_not_gt fun l => no' ⟨e,⟨h,l⟩,g⟩)
    obtain ⟨t',r⟩ := h.sameTime k (eq h k g) t
    have ne1 : e.1 ≠ f.2.1 := by rw [r]; exact k.ne1
    have ne2 : e.1 ≠ f.2.2 := by rw [r]; exact k.ne2
    unfold lo at t
    unfold hi at t'
    rw [← r] at t t'
    exact Prod.ext r (Prod.ext (a.m_inj h.ne1 ne1 t) (a.m_inj h.ne2 ne2 t'))

def ends (e : Step n) : Finset (Edge n) := {(e.1,e.2.1),(e.1,e.2.2)}
noncomputable def singles : Finset (Step n) := Z.firsts Z.start ∪ Z.firsts Z.finish

theorem singles_le : (Z.singles.biUnion ends).card ≤ 4 * Z.bins.card := by
  have s := Z.firsts_le Z.start (fun h k => h.start_lower k) (fun _ h => Z.in_bins _ h.fst _)
  have t := Z.firsts_le Z.finish (fun h k => h.finish_lower k) (fun _ h => Z.in_bins _ h.snd _)
  have u : Z.singles.card ≤ Z.bins.card + Z.bins.card :=
    (card_union_le _ _).trans (Nat.add_le_add s t)
  have e := union_est Z.singles ends 2 (fun i _ => by
    unfold ends
    exact (card_insert_le _ _).trans (by simp))
  omega

noncomputable def missing : Finset (Edge n) := by
  classical
  exact (Z.A ×ˢ Z.T).filter fun p => ¬ Z.Served p.1 p.2

theorem coverage : Z.missing.card ≤ 100 * (S.sides.card + n) + 4*Z.T.card^2 := by
  classical
  have sub : Z.missing ⊆ Z.localLoss ∪ Z.singles.biUnion ends := by
    rintro ⟨p,j⟩ m
    obtain ⟨u,v⟩ := mem_filter.mp m
    obtain ⟨hp,hj⟩ := mem_product.mp u
    by_cases q : (p,j) ∈ Z.localLoss
    · exact mem_union_left _ q
    obtain ⟨e,h,x⟩ := pass_at hp hj q
    have lonely : e ∈ Z.singles := by
      rcases serve h with b | b | b
      · exfalso
        change ¬Z.Served p j at v
        rcases x with x | x <;> cases x
        · exact v b.1
        · exact v b.2
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,b⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,b⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨e,lonely,by simpa only
      [ends,mem_insert,mem_singleton] using x⟩)
  have t := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add Z.local_bound Z.singles_le))
  have b := Z.bins_bound
  omega

end Lax331100Proofs.Direct.Zone
