import BoardChronicle
import PortChartBoundaryRenewal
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

theorem ordinary : Gauge.Plain u w k a ↔ Ground u w k a ∧
    ∀j, Child w j k → ¬ Ground u w j a := by
  constructor
  · exact fun h => ⟨h.1,fun j c g => Bool.false_ne_true ((h.2 j c).symm.trans g.2)⟩
  rintro ⟨t,z⟩
  refine ⟨t,fun j c=>?_⟩
  exact Bool.eq_false_iff.mpr (fun n=>z j c ⟨t.1,n⟩)

/-- Translation between logical keys is read from the actual inverse alias. -/
structure Chart (u : Input F P) (w v : Books P) (back : Nat→Nat) : Prop where
  exactKey : ∀i,i∈w.cs ↔ ∃j∈v.cs,back j=i
  once : ∀i∈v.cs,∀j∈v.cs,back i=back j→i=j
  real : ∀i∈v.cs,Ground u v i = Ground u w (back i)
  child : ∀i∈v.cs,∀j∈v.cs,Child v i j ↔ Child w (back i) (back j)

variable {back : Nat→Nat}
theorem Chart.key (a : Chart u w v back) (m:i∈v.cs) : back i∈w.cs :=
  (a.exactKey _).mpr ⟨i,m,rfl⟩

theorem Chart.ordinary (a : Chart u w v back) (m:i∈v.cs) :
    Gauge.Plain u v i l ↔ Gauge.Plain u w (back i) l := by
  rw [Chronicle.ordinary,Chronicle.ordinary,a.real i m]
  apply and_congr_right
  intro _
  constructor
  · intro t j h
    obtain ⟨q,mq,rfl⟩:=(a.exactKey _).mp h.key
    rw [←a.real q mq]
    exact t q ((a.child q mq i m).mpr h)
  intro t j h
  rw [a.real j h.key]
  exact t _ ((a.child j h.key i m).mp h)

theorem Placement.rebind (p : Placement u w f label) (a : Chart u w v back) :
    Placement u v f (fun i=>label (back i)) := by
  refine ⟨p.base,fun _ m=>p.high _ (a.key m),
    fun i m j n e=>a.once i m j n (p.inj _ (a.key m) _ (a.key n) e),?_,?_⟩
  · intro x
    rw [p.reach]
    constructor
    · rintro ⟨i,m,rfl⟩
      obtain ⟨j,n,rfl⟩:=(a.exactKey _).mp m
      exact ⟨j,n,rfl⟩
    rintro ⟨j,n,rfl⟩
    exact ⟨_,a.key n,rfl⟩
  intro k m x
  rw [p.stems _ (a.key m),Names,Names,a.ordinary m]
  apply or_congr_right
  constructor
  · rintro ⟨i,c,rfl⟩
    obtain ⟨j,n,rfl⟩:=(a.exactKey _).mp c.key
    exact ⟨j,(a.child j n _ m).mpr c,rfl⟩
  rintro ⟨i,c,rfl⟩
  exact ⟨_,(a.child _ c.key _ m).mp c,rfl⟩

open Compact
variable [Field F] [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
theorem onAlias {t : Alias} (a : Compact.Fixed u t) (b : Alias) :
    Chart u w (Compact.ledger t b w) b.get := by
  constructor
  · intro i
    constructor
    · exact fun m=>⟨_,b.mem.mpr m,b.decode _⟩
    rintro ⟨j,n,rfl⟩
    obtain ⟨k,m,rfl⟩:=List.mem_map.mp n
    rwa [b.decode]
  · intro i m j n e
    obtain ⟨k,m,rfl⟩:=List.mem_map.mp m
    obtain ⟨l,n,rfl⟩:=List.mem_map.mp n
    rw [b.decode,b.decode] at e
    exact congrArg _ e
  · intro i m
    obtain ⟨k,m,rfl⟩:=List.mem_map.mp m
    rw [b.decode,a.ground]
  intro i m j n
  obtain ⟨k,m,rfl⟩:=List.mem_map.mp m
  obtain ⟨l,n,rfl⟩:=List.mem_map.mp n
  rw [b.decode,b.decode]
  exact Compact.child _ _ _ _ _

theorem contact (a:h.Contact sc u) : Chart u h.ledger (reserve h.board) id := by
  have eq (i:Nat) : i∈h.ledger.cs ↔ i∈(reserve h.board).cs := a.annotation.all.mem_iff.symm.trans List.mem_reverse.symm
  refine ⟨fun i=>by simpa only [id_eq,exists_eq_right] using eq i,
    fun _ _ _ _ e=>e,fun i m=>pointwiseContact a ((eq i).mpr m),
    fun _ _ j m=>Heritage.childrenContact a ((eq j).mpr m)⟩

theorem Placement.restart (p : Placement u h.ledger f label)
    (r : h.Restart sc u routes) :
    Placement u (accounts (PortController.span u) (reserve h.board)) f
      (fun k=>label ((cut (reserve h.board)).get k)) := by
  have real := (Indexed.station r.present.base r.present.even).fixedReal r.present.even
  exact (p.rebind (contact r.contact)).rebind (onAlias real _)


#print axioms Placement.restart
end PortChart.Exit.Chronicle
