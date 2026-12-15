import PortAliasWheel
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Signed fresh-phase charts: preserve the exact digit charges, entry
admissibility and direct-child parity addresses after compaction. -/
namespace PortChart.Exit.Compact
open Lean.Grind ParityCode ParityLayout ParityBud ForestLine.Executable
open PortController (fullLabels span)
open SinglePortStart
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {F P : Type} {n i j k : Nat} {g : ForestLine.Executable.Shelf F} {w : Books P}

open Reopen
variable {a b : Alias} {x y l : Nat} {L K : List Nat}

open ParityPrice (Lex)
open PortController (grand totalColumns)
open ParityPivotDual (col)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

variable {u : Input F P} {sc : Scalars P} {s : Frontline F P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {origin : Lex P}
  {h₀ : Harvest F P} {e : Nat×Nat}

open Reopen.Gauge Reopen.Gauge.Heritage
open PortChart.Street (Wheel)

def disc (b : Alias) (z : Disc) : Disc := ⟨wheel (weave b) z.wheel,z.parity⟩

theorem child (a b : Alias) (w : Books P) (j k : Nat) :
    Child (ledger a b w) (b.put j) (b.put k) ↔ Child w j k := by
  constructor
  · intro h
    refine ⟨b.mem.mp h.key,fun e=>h.ne (congrArg _ e),(below _ _ _ _ _).mp h.below,?_⟩
    intro l ml jl lk
    simpa only [b.put_eq] using h.direct _ (b.mem.mpr ml) ((below _ _ _ _ _).mpr jl) ((below _ _ _ _ _).mpr lk)
  intro h
  refine ⟨b.mem.mpr h.key,fun e=>h.ne (b.put_eq.mp e),(below _ _ _ _ _).mpr h.below,?_⟩
  intro l ml jl lk
  obtain ⟨l,m,rfl⟩:=List.mem_map.mp ml
  simpa only [b.put_eq] using h.direct l m ((below _ _ _ _ _).mp jl) ((below _ _ _ _ _).mp lk)

theorem Fixed.ground (p : Fixed u a) (b : Alias) (w : Books P) (k : Nat) :
    Ground u (ledger a b w) (b.put k)=Ground u w k := by
  funext i
  by_cases m : 2*i∈ends (graph u)
  · simp only [Ground,ledger,b.decode,p.back m]
  simp [Ground,m]

theorem Fixed.plain (p : Fixed u a) (b : Alias) (q : Gauge.Plain u (ledger a b w) (b.put k) l) :
    Gauge.Plain u w k l := by
  have h : Ground u w k l := by rw [←p.ground b];exact q.1
  refine ⟨h,?_⟩
  intro j hj
  simpa only [ledger,b.decode,p.back h.1] using q.2 _ ((child _ _ _ _ _).mpr hj)

theorem Fixed.point (p : Fixed u a) (ev : u.m%2=0) (m : 2*i∈ends (graph u)) (v : Bool) :
    a.get (Gauge.point i v)=Gauge.point i v := by
  apply p.back
  rw [graph,fullLabels _ ev,←totalColumns _ ev,List.mem_range] at m ⊢
  unfold Gauge.point
  split <;> omega

variable {z : Disc}

theorem Fixed.bearings (p : Fixed u a) (ev : u.m%2=0) (b : Alias) (mk : k∈w.cs)
    (h : Bearings sc u L w k z) :
    Bearings sc u L (ledger a b w) (b.put k) (disc b z) := by
  constructor
  · rw [p.ground]
    exact wheelChart _ h.chart
  · rw [tip_eq _ _ mk]
    simpa only [ledger,disc,wheel,a.decode] using h.total
  · rw [b.every]
    intro j hj
    have c := (child a b w j k).mp hj
    obtain ⟨used,slot,pay⟩:=h.marked _ c
    rw [p.ground,p.ground,←childAddr,bud_eq _ _ c.key]
    refine ⟨?_,fun i=>(aliasSlot _).trans (slot i),?_⟩
    · simpa only [disc,wheel,(weave b).decode] using used
    rw [Charge,tip_eq _ _ mk]
    simpa only [Charge,ledger,disc,wheel,a.decode,(weave b).decode] using pay
  intro i hi
  have t := p.plain b hi
  obtain ⟨used,slot,pay⟩:=h.plain _ t
  rw [p.ground,←plainAddr b i]
  refine ⟨?_,fun j=>(aliasSlot _).trans (slot j),?_⟩
  · simpa only [disc,wheel,(weave b).decode] using used
  rw [Charge,tip_eq _ _ mk]
  simpa only [Charge,ledger,disc,wheel,a.decode,(weave b).decode,p.point ev t.1.1] using pay

theorem Fixed.positioned (p : Fixed u a) (ev : u.m%2=0) (b : Alias)
    (h : PositionedAll sc u g w) : PositionedAll sc u (chart a g) (ledger a b w) := by
  intro i mi
  obtain ⟨k,mk,rfl⟩:=List.mem_map.mp mi
  obtain ⟨z,f,v⟩:=h k mk
  refine ⟨disc b z,p.bearings ev b mk f,?_⟩
  intro j on exposed
  rw [visible _ _ mk] at exposed
  simp only [ledger,b.decode] at on
  rw [Admits,p.ground,height_eq,start_eq _ _ mk]
  exact certified _ (v _ on exposed)

#print axioms Fixed.bearings
#print axioms Fixed.positioned
end PortChart.Exit.Compact
