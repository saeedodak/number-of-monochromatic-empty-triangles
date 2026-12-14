import Lax331100Proofs.Bins

namespace Lax331100Proofs.Direct.Zone
open Finset Lax331100.Geometry Lax331100.Observations Lax331100.Contacts
open Lax331100.Model.Base Lax331100Proofs.Audit.Base
variable {n : ℕ} {S : Sample n} {a : Axes S} {Z : Zone a} {e f : Step n}

theorem sideUniform {i p q z : Fin n} (hp : p ∈ Z.A) (hq : q ∈ Z.A) (ht : i ∈ Z.T)
    (c : Unused S i p) (d : Unused S i q) (ne : z ≠ i)
    (sign : Z.bin i (a.m p i) = Z.bin i (a.m q i)) (used : ¬Unused S i z) :
    (0 < D S p z i ∧ 0 < D S q z i) ∨ (D S p z i < 0 ∧ D S q z i < 0) := by
  have arc : (i,z) ∈ arcs S := by
    by_cases h : (i,z) ∈ S.sides
    · exact mem_union_left _ h
    · have h' : (z,i) ∈ S.sides := Classical.byContradiction (fun g => used ⟨h,g⟩)
      exact mem_union_right _ (mem_image.mpr ⟨_,h',rfl⟩)
  have cut : z ∈ Z.cuts i := mem_union_right _ (mem_filter.mpr ⟨mem_univ _,arc⟩)
  have eq (j : Fin n) : D S j z i =
      (a.x j - a.x i) * (a.b z (a.m j i) - a.b i (a.m j i)) := by
    rw [a.symm j i,← a.line_det]
    exact (cyc _ _ _).symm
  rw [eq,eq]
  rcases Z.signs i hp hq ht c d cut ne sign with ⟨u,v⟩ | ⟨u,v⟩
  · exact .inl ⟨mul_pos_of_neg_of_neg (sub_neg.mpr (Z.apart _ hp _ ht)) (sub_neg.mpr u),
      mul_pos_of_neg_of_neg (sub_neg.mpr (Z.apart _ hq _ ht)) (sub_neg.mpr v)⟩
  · exact .inr ⟨mul_neg_of_neg_of_pos (sub_neg.mpr (Z.apart _ hp _ ht)) (sub_pos.mpr u),
      mul_neg_of_neg_of_pos (sub_neg.mpr (Z.apart _ hq _ ht)) (sub_pos.mpr v)⟩

namespace Pass
theorem pos (h : Z.Pass e) : 0 < D S e.1 e.2.1 e.2.2 :=
  (a.right (Z.apart _ h.row _ h.fst) (Z.apart _ h.row _ h.snd)).mpr h.lt

theorem turnPos (h : Z.Pass e) : 0 < D S e.2.1 e.2.2 e.1 := by
  have d := h.pos
  unfold D at *
  rw [cyc] at d
  exact d

theorem empty (h : Z.Pass e) (l : Fin n) :
    ¬ Lax331100.Recovery.interior S e.2.1 e.2.2 e.1 l := by
  intro t
  have u := rotateInside (rotateInside t)
  have hl := Z.closed (Z.sub h.row) (Z.inc h.fst) (Z.inc h.snd) u
  obtain ⟨r,s,w,_,hs,hw,sum,val⟩ := a.x_inside u
  have first := Z.apart _ h.row _ h.fst
  have last := Z.apart _ h.row _ h.snd
  have lt : a.x e.1 < a.x l := by
    linarith only [val,mul_pos hs (sub_pos.mpr first),mul_pos hw (sub_pos.mpr last),
      congrArg (fun x => x*a.x e.1) sum]
  obtain ⟨u1,u2⟩ := sector_signs S h.pos u
  exact h.free _ hl lt ((a.right first lt).mp u1) ((a.right lt last).mp u2)

theorem repeated (h : Z.Pass e) (k : Z.Pass f) (time : lo a f < lo a e)
    (s : Z.start f = Z.start e) (t : Z.finish f = Z.finish e) :
    Nonempty (Repeated S e.1 e.2.1 e.2.2) := by
  have same1 : f.2.1 = e.2.1 := congrArg (fun w : Fin n × ℕ => w.1) s
  have same2 : f.2.2 = e.2.2 := congrArg (fun w : Fin n × ℕ => w.1) t
  have nd := h.turnPos
  have nd' := k.turnPos
  rw [same1,same2] at nd'
  have ne : e.1 ≠ f.1 := by
    intro g
    unfold lo at time
    rw [same1,g] at time
    exact (lt_irrefl _ time)
  let c := Chart.chart S e.2.2 e.2.1 e.1
  have cp : c e.2.1 = P := Chart.origin _ _ _ _
  have cq : c e.2.2 = Q := Chart.first S nd.ne'
  have pd : 0 < (c e.1).2 := div_pos nd nd
  have pf : 0 < (c f.1).2 := div_pos nd' nd
  refine ⟨⟨f.1,ne,h.mixed,nd.ne',pf,h.empty,?_,?_⟩⟩
  · rw [← same1,← same2]
    exact k.empty
  · intro z _ hz hu hv
    change 0 < (c z).2 at hz
    change Between (Lax331100.Model.Base.U (c e.1)) (Lax331100.Model.Base.U (c f.1)) (Lax331100.Model.Base.U (c z)) at hu
    change Between (V (c e.1)) (V (c f.1)) (V (c z)) at hv
    have same {i} (hi : i ∈ Z.T) (c1 : Unused S i e.1) (c2 : Unused S i f.1)
        (eq : Z.bin i (a.m f.1 i) = Z.bin i (a.m e.1 i)) (zi : z ≠ i)
        (used : ¬Unused S i z) :
        (0 < orient (c e.1) (c z) (c i) ∧ 0 < orient (c f.1) (c z) (c i)) ∨
        (0 < orient (c z) (c e.1) (c i) ∧ 0 < orient (c z) (c f.1) (c i)) := by
      rw [flip (c z) (c e.1),flip (c z) (c f.1)]
      unfold c
      rw [Chart.scale S nd.ne',Chart.scale S nd.ne']
      rcases sideUniform h.row k.row hi c1 c2 zi eq.symm used with ⟨x,y⟩ | ⟨x,y⟩
      · exact .inl ⟨div_pos x nd,div_pos y nd⟩
      · exact .inr ⟨neg_pos.mpr (div_neg_of_neg_of_pos x nd),
          neg_pos.mpr (div_neg_of_neg_of_pos y nd)⟩
    constructor
    · by_contra v
      have u := k.clean1
      have m : Z.bin f.2.1 (a.m f.1 f.2.1) = Z.bin e.2.1 (a.m e.1 e.2.1) := congrArg Prod.snd s
      rw [same1] at u m
      have zi : z ≠ e.2.1 := by intro eg; rw [eg,cp] at hz; exact (lt_irrefl _ hz)
      have hh := same h.fst h.clean1 u m zi v
      rw [cp] at hh
      rcases hh with ⟨x,y⟩ | ⟨x,y⟩
      · exact hu.2.not_gt (max_lt ((on_P pd hz).mpr x) ((on_P pf hz).mpr y))
      · exact hu.1.not_gt (lt_min ((on_P hz pd).mpr x) ((on_P hz pf).mpr y))
    · by_contra v
      have u := k.clean2
      have m : Z.bin f.2.2 (a.m f.1 f.2.2) = Z.bin e.2.2 (a.m e.1 e.2.2) := congrArg Prod.snd t
      rw [same2] at u m
      have zi : z ≠ e.2.2 := by intro eg; rw [eg,cq] at hz; exact (lt_irrefl _ hz)
      have hh := same h.snd h.clean2 u m zi v
      rw [cq] at hh
      rcases hh with ⟨x,y⟩ | ⟨x,y⟩
      · exact hv.1.not_gt (lt_min ((on_Q pd hz).mpr x) ((on_Q pf hz).mpr y))
      · exact hv.2.not_gt (max_lt ((on_Q hz pd).mpr x) ((on_Q hz pf).mpr y))

end Pass

theorem reverse_contact {d y v : Fin n} (h : Contact S d y v) : Contact S d v y := by
  obtain ⟨j,s,t,e,g,i,k,no⟩ := h
  have eq (q) : side S v y q (-s) ↔ side S y v q s := by
    unfold side
    rw [flip,neg_mul_neg]
  exact ⟨j,-s,t,(eq _).mpr e,(eq _).mpr g,k,i,fun q hq => no q ((eq _).mp hq)⟩

def Served (Z : Zone a) (p y : Fin n) := ∃ v ∈ Z.T, Contact S p y v

theorem serve (h : Z.Pass e) :
    (Z.Served e.1 e.2.1 ∧ Z.Served e.1 e.2.2) ∨
    Z.FirstAt Z.start e ∨ Z.FirstAt Z.finish e := by
  rcases repeat_or_first h with ⟨f,⟨k,l⟩,s,t⟩ | w
  · obtain ⟨r⟩ := h.repeated k l s t
    have c := Observations.to_contact S r
    exact .inl ⟨⟨_,h.snd,c⟩,⟨_,h.fst,reverse_contact c⟩⟩
  · exact .inr w

end Lax331100Proofs.Direct.Zone
