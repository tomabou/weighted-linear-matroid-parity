import BoardChronicleRoot
namespace PortChart.Exit.Chronicle
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open PortController (grand)
open FiveRoundsLedger (Family Fork below nodes kids)
open PortLedger (Forest Valid Record cuts FamilyDrop)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
variable {F P : Type} [IntModule P] [LE P] {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w v : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y a b g : Nat} {L : List Nat} {f : Family} {d : Record} {label : Nat→Nat}

def issue (label:Nat→Nat) (k x:Nat) (j:Nat) := if j=k then x else label j

/-- Abstract interface of a checked new normal cut. `front` is proved
    on its physical marked/unmarked units, not assumed by its callers. -/
structure Insert (u : Input F P) (w v : Books P) (label : Nat→Nat) (k : Nat) (L : List Nat) : Prop where
  even : u.m%2=0
  fresh : k∉w.cs
  keys : v.cs=k::w.cs
  basis : ∀j∈w.cs,v.sets j=w.sets j
  top : Top v k
  exactSlots : ∀i, i∈L ↔ Names u v label k i
  front : ∀i∈L,∀j∈w.cs,¬Names u w label j i
  live : L≠[]
  distinct : L.Nodup
  legal : ∀i,L=[i]→i<grand u

namespace Insert
variable (m:Insert u w v label k L)
include m
theorem key (mj:j∈w.cs) : j≠k := fun e=>m.fresh (e ▸ mj)
theorem older (c:Child v j k) : j∈w.cs := by
  have jv:=c.key
  rw [m.keys] at jv
  exact (List.mem_cons.mp jv).resolve_left c.ne

theorem before (mi:i∈w.cs) : Child v j i ↔ Child w j i := by
  have pull (a b:Nat) (ma:a∈w.cs) (mb:b∈w.cs): Below v.sets a b ↔ Below w.sets a b := by
    unfold Below
    simp only [m.basis _ ma,m.basis _ mb]
  constructor
  · intro c
    have key:=c.key
    rw [m.keys] at key
    have mj:j∈w.cs:=(List.mem_cons.mp key).resolve_left (fun e=>m.key mi
      (m.top.2 i (m.keys.symm ▸ List.mem_cons_of_mem _ mi) (e ▸ c.below)))
    exact ⟨mj,c.ne,(pull j i mj mi).mp c.below,
      fun l ml lo hi=>c.direct l (m.keys.symm ▸ List.mem_cons_of_mem _ ml)
        ((pull j l mj ml).mpr lo) ((pull l i ml mi).mpr hi)⟩
  intro c
  refine ⟨m.keys.symm ▸ List.mem_cons_of_mem _ c.key,c.ne,(pull j i c.key mi).mpr c.below,?_⟩
  intro l ml lo hi
  rw [m.keys] at ml
  have n:l∈w.cs:=(List.mem_cons.mp ml).resolve_left (fun e=>m.key mi
    (m.top.2 i (m.keys.symm ▸ List.mem_cons_of_mem _ mi) (e ▸ hi)))
  exact c.direct l n ((pull j l c.key n).mp lo) ((pull l i n mi).mp hi)

theorem prior (mi:i∈w.cs) : Names u v (issue label k x) i b ↔ Names u w label i b := by
  have body : Gauge.Plain u v i b ↔ Gauge.Plain u w i b := by
    simp only [Gauge.Plain,Ground,m.basis i mi,m.before mi]
    refine and_congr_right (fun _=>?_ )
    exact forall_congr' fun j=>imp_congr_right fun c=>by rw [m.basis j c.key]
  rw [Names,Names,body]
  apply or_congr_right
  simp only [m.before mi]
  exact exists_congr fun j=>and_congr_right fun c=>by rw [issue,ite_eq_right (m.key c.key)]

theorem now : Names u v (issue label k x) k b ↔ b∈L := by
  rw [m.exactSlots,Names,Names]
  apply or_congr_right
  exact exists_congr fun j=>and_congr_right fun c=>by rw [issue,ite_eq_right c.ne]

theorem unlocked (p:Placement u w f label) : Adjoin f L := by
  refine ⟨m.live,m.distinct,?_,?_,?_⟩
  · intro i hi
    rw [member,p.base,List.mem_range,p.reach]
    rcases (m.exactSlots _).mp hi with plain|⟨j,c,e⟩
    · exact .inl (small m.even plain)
    exact .inr ⟨j,m.older c,e⟩
  · intro i hi h
    obtain ⟨x,a⟩:=hasParent.mp h
    obtain ⟨j,mj,rfl⟩:=(p.reach _).mp a.root
    exact m.front i hi j mj ((p.stems _ mj _).mp a)
  intro i e
  rw [p.base,List.mem_range]
  exact m.legal i e

theorem root (p:Placement u w f label) (room:grand u≤x) (fresh:x∉cuts f) :
    Placement u v (graft f x L) (issue label k x) := by
  have base:(graft f x L).singles=f.singles := by
    match L with
    | [] | [_] | _::_::_ => rfl
  have new : issue label k x k=x:= ite_eq_left rfl
  have old (i:Nat) (mi:i∈w.cs) : issue label k x i=label i:=ite_eq_right (m.key mi)
  have ne (i:Nat) (mi:i∈w.cs) : label i≠x:=fun e=>fresh ((p.reach _).mpr ⟨_,mi,e⟩)
  refine ⟨base.trans p.base,?_,?_,?_,?_⟩
  · intro i hi; rw [m.keys] at hi
    rcases List.mem_cons.mp hi with rfl|hi
    · rwa [new]
    rw [old _ hi];exact p.high _ hi
  · intro i hi j hj eq; rw [m.keys] at hi hj
    rcases List.mem_cons.mp hi with rfl|mi <;> rcases List.mem_cons.mp hj with rfl|mj
    · rfl
    · rw [new,old _ mj] at eq;exact False.elim (ne _ mj eq.symm)
    · rw [old _ mi,new] at eq;exact False.elim (ne _ mi eq)
    rw [old _ mi,old _ mj] at eq
    exact p.inj _ mi _ mj eq
  · intro a
    rw [roots m.live,m.keys,p.reach]
    constructor
    · rintro (rfl|⟨i,hi,rfl⟩)
      · exact ⟨_,List.mem_cons_self,new⟩
      exact ⟨_,List.mem_cons_of_mem _ hi,old _ hi⟩
    rintro ⟨i,hi,rfl⟩
    rcases List.mem_cons.mp hi with rfl|hi
    · exact .inl new
    exact .inr ⟨_,hi,(old _ hi).symm⟩
  intro i hi b
  rw [m.keys] at hi
  rcases List.mem_cons.mp hi with rfl|hi
  · rw [new,branches,m.now]
    exact ⟨fun a=>a.elim (fun q=>q.2) (fun d=>False.elim (fresh d.root)),fun t=>.inl ⟨rfl,t⟩⟩
  rw [old _ hi,branches,m.prior hi,p.stems _ hi]
  exact or_iff_right (fun a=>ne _ hi a.1.symm)

end Insert


#print axioms Insert.unlocked
#print axioms Insert.root
end PortChart.Exit.Chronicle
