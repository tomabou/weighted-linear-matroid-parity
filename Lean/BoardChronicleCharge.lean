import BoardChronicleBudget
namespace PortChart.Exit.Chronicle
open Lean.Grind ParityCode ParityPrice ParityBud ParityConnectGate ParityPeelPass
  ForestLine.Executable
open Reopen Reopen.Gauge Reopen.Gauge.Heritage
open PortController (grand)
open FiveRoundsLedger (Family below nodes kids)
open PortLedger (Forest Valid Record cuts FamilyDrop)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
variable {F P : Type} [IntModule P] [LE P] {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w v : Books P}
  {routes : Nat→List Nat} {storage : Nat→Nat→List Nat} {h : Harvest F P}
  {k l i j x y a b g : Nat} {L : List Nat} {f : Family} {d : Record} {label : Nat→Nat}
variable [Field F] [DecidableEq F] [DecidableLE P] [DecidableEq P]
  [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {D r t : Nat} {c : Cutout}
open PortPivot ParityLayout ParitySenderTrack
open ForestLine.Executable (Cutout)
local notation "At" => s.desk.s.g.block
local notation "Gate" => s.desk.s.gate
local notation "Span" => c.keys s.desk.s.g.block
local notation "New" => w.folder s.desk c t b
local notation "K" => Desk.spare w.cs
open PortLedger (Outside Valid Record UniqueIn)
open PortPulse (Calls pause active make)
open FiveScanOuter (Chain)
variable {o : PortLedger.Outside} {prior : Calls} {δ : Lex P} {new : Record}
open Station (forgetKey)
open BoardCalendar (Log)
variable {z : Frontline F P} {l₀:Log F P} {q:Pocket F P} {a₀:RoundState sc u s w routes storage}
open BoardCalendar (Sample Adjust)
open FiveStoreBudget (adds forced)
open PortOuterCalendar (tasks)
open PortPrefix (Extends size)
open PortBill (lines physical)
open PortBufferStart (blank)
open PortEpoch (Account)
variable {V W Z : PortPrefix.Book F P} {pts : List (Sample F P)} {clock : Sample F P}
  {rank rem : Nat} {d' : Record}



/-- A literal log-prefix change counted against one strictly decreasing
    event. Kept separate from the program-counter execution theorem. -/
structure Action (n:Nat) (d d':Record) (V W:PortPrefix.Book F P) : Prop where
  extend : Extends V W
  queries : W.log.queries.length ≤ V.log.queries.length+42*PortBill.physical n
  batches : FiveBill.touches W.log.edits ≤ FiveBill.touches V.log.edits+PortBill.physical n
  adds : FiveStoreBudget.adds W.log.edits+reward d ≤ FiveStoreBudget.adds V.log.edits+reward d'+3
  clear : forced W.log.edits=forced V.log.edits
  calls : W.log.outer.length≤V.log.outer.length+1
  internal : W.log.inner=V.log.inner

theorem Cash.advance (p:Cash u d rank V) (r:rem<rank)
    (a:Action u.n d d' V W) : Cash u d' rem W := by
  have mul (n:Nat) : rem*n+n≤rank*n := by
    rw [←Nat.succ_mul]
    exact Nat.mul_le_mul_right n r
  refine ⟨?_,?_,?_,a.clear.trans p.clear,?_,a.internal.trans p.internal⟩
  · have q:=mul (42*PortBill.physical u.n)
    have x:=a.queries
    have y:=p.queries
    omega
  · have q:=mul (PortBill.physical u.n)
    have x:=a.batches
    have y:=p.batches
    omega
  · have x:=a.adds
    have y:=p.inserts
    omega
  have x:=a.calls
  have y:=p.calls
  omega

theorem Cash.step (p:Cash u d rank V) (r:rem<rank)
    (a:Action u.n d d' V W) (live:Active u s w d' label)
    (j:Journal sc u W pts) (legal:u.Legal)
    (stored : ∃ t, FiveStoreBudget.run (FiveBound.width u.n) (FiveStore.initial W.initial)
      W.log.edits = some (t,W.resets)) :
    Cash u d' rem W ∧ Account u.n W ∧ Extends V W ∧ adds W.log.edits≤111*lines u.m u.n+4 :=
  let pay:=p.advance r a
  ⟨pay,pay.account live j legal stored,a.extend,pay.bound live⟩

theorem Cash.scan {a:Sample F P} (p:Cash u d rank V) (r:rem<rank) :
    Cash u d rem (PortOuterDebit.put V a.shot) ∧
    Extends V (PortOuterDebit.put V a.shot) ∧ size V<size (PortOuterDebit.put V a.shot) := by
  have m:=PortOuterDebit.more V a.shot
  have e:Action u.n d d V (PortOuterDebit.put V a.shot):=by
    refine ⟨m.1,Nat.le_add_right _ _,Nat.le_add_right _ _,Nat.le_add_right _ _,rfl,?_,rfl⟩
    simp [PortOuterDebit.put]
  exact ⟨p.advance r e,m.1,by rw [m.2];exact Nat.lt_succ_self _⟩

theorem Journal.still (p:Journal sc u V pts) (eq:W.log.outer=V.log.outer) :
    Journal sc u W pts := ⟨eq.trans p.exactOut,p.within,p.chain⟩

def Tail (sc:Scalars P) (pts:List (Sample F P)) (l:Log F P) :=
  ∀ a,pts.getLast?=some a → (∀ t,a.cap=some t→0≤t) ∧
    ∃ δ,a.timed sc=some δ ∧ Adjust sc (a.s.tick δ) l

theorem Tail.advance {l:Log F P} (p:Tail sc pts l₀) (path:Adjust sc l₀ l) :
    Tail sc pts l := by
  intro a ma
  obtain ⟨ok,δ,m,prev⟩:=p a ma
  exact ⟨ok,δ,m,prev.thenDo path⟩

theorem snocChain {A:Type} {R:A→A→Prop} {xs:List A} {y:A}
    (p:Chain R xs) (t:∀x,xs.getLast?=some x→R x y) : Chain R (xs++[y]) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨t x rfl,True.intro⟩
    | cons a xs => exact ⟨p.1,ih p.2 (fun b m=>t b m)⟩

theorem Journal.record (p:Journal sc u V pts) (prev:Tail sc pts clock.s)
    (room : ∀ i∈clock.s.desk.shelf.axes, i<PortBill.physical u.n) :
    Journal sc u (PortOuterDebit.put V clock.shot) (pts++[clock]) := by
  refine ⟨?_,?_,snocChain p.chain prev⟩
  · simp only [PortOuterDebit.put,p.exactOut,tasks,List.map_append,List.map_cons,List.map_nil]
  intro a m
  rcases List.mem_append.mp m with prior|last
  · exact p.within a prior
  rw [List.mem_singleton.mp last]
  exact room

theorem Tail.record (pts:List (Sample F P)) (clock:Sample F P)
    (ok:∀ t,clock.cap=some t→0≤t) (fire:clock.timed sc=some δ)
    (path:Adjust sc (clock.s.tick δ) l₀) : Tail sc (pts++[clock]) l₀ := by
  intro a m
  have eq : clock=a:=by simpa using m
  subst a
  exact ⟨ok,δ,fire,path⟩

#print axioms Cash.advance
#print axioms Cash.step
#print axioms Cash.scan
#print axioms Journal.record
#print axioms Tail.record
end PortChart.Exit.Chronicle
