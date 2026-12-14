import BoardChronicleFoldPay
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

open FiveStore (Mat Store Op)
open PortPulseRetire (retired ops)
open PortClip (action released)
open PortCue (sweptBook opcode)
open Sweeper (deck order)
open FiveRoundsWork (Batch Visits)
open FiveBill (touches)
variable {es fs : List (Op F)} {ds : List Nat} {bs : List Batch} {N M J n k₀ : Nat}
  {owner : Nat→Nat} {old cur : Store F}



open PortOuterDebit (put)
open BoardCalendar (History)
theorem Action.measured (e:Action n d d' V W) : size V≤size W := by
  have a:=e.extend.edits.length_le
  have b:=e.extend.reads.length_le
  have c:=e.extend.outer.length_le
  have y:=e.extend.inner.length_le
  unfold PortPrefix.size
  omega

theorem Action.tick (e:Action n d d' V W) (same:W.log.outer=V.log.outer) (a:Sample F P) :
    Action n d d' V (put W a.shot) ∧ size V < size (put W a.shot) := by
  have q:=PortOuterDebit.more W a.shot
  have h:=e.extend
  have z:=q.1
  have g : Extends V (put W a.shot) :=
    ⟨h.same.trans z.same,h.edits.trans z.edits,h.reads.trans z.reads,
      h.outer.trans z.outer,h.inner.trans z.inner⟩
  refine ⟨⟨g,e.queries,e.batches,e.adds,e.clear,?_,e.internal⟩,?_⟩
  · simp [put,same]
  rw [q.2]
  exact Nat.lt_succ_of_le e.measured

theorem Action.plain (V:PortPrefix.Book F P) (n:Nat) (d:Record) :
    Action n d d V V := by
  refine ⟨⟨rfl,List.prefix_refl _,List.prefix_refl _,List.prefix_refl _,List.prefix_refl _⟩,
    Nat.le_add_right _ _,Nat.le_add_right _ _,Nat.le_add_right _ _,rfl,Nat.le_succ _,rfl⟩

theorem Action.sweep (V:PortPrefix.Book F P) (d:Record) (h:Station sc u s w)
    (p:Sweeper.Plays (PortBill.physical u.n) old (deck s (order s)) cur) :
    Action u.n d d V (sweptBook u s V) :=
  (Patch.swept h p).dispatch (by omega) rfl rfl rfl rfl rfl

theorem Cash.pulse (prior:Cash u d rank V) (jrn:Journal sc u V pts)
    (act:Action u.n d d' V W) (same:W.log.outer=V.log.outer)
    (prev:Tail sc pts clock.s) (area:∀i∈clock.s.desk.shelf.axes,i<PortBill.physical u.n)
    (nonneg:∀t,clock.cap=some t→0≤t) (fire:clock.timed sc=some δ)
    (path:Adjust sc (clock.s.tick δ) l₀)
    (decrease:rem<rank) (post:Active u z v d' label) (legal:u.Legal)
    (stored:∃t,FiveStoreBudget.run (FiveBound.width u.n)
      (FiveStore.initial W.initial) W.log.edits=some (t,W.resets)) :
    let U:=put W clock.shot
    Cash u d' rem U ∧ Journal sc u U (pts++[clock]) ∧ Tail sc (pts++[clock]) l₀ ∧
    Account u.n U ∧ Extends V U ∧ size V<size U ∧ adds U.log.edits≤111*lines u.m u.n+4 := by
  obtain ⟨bill,strict⟩:=act.tick same clock
  have trace:=(jrn.still same).record prev area
  obtain ⟨cash,acc,ext,room⟩:=prior.step decrease bill post trace legal stored
  exact ⟨cash,trace,Tail.record _ _ nonneg fire path,acc,ext,strict,room⟩


#print axioms Cash.pulse
#print axioms Action.sweep
#print axioms Action.tick
end PortChart.Exit.Chronicle
