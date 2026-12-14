import BoardChronicleReserve
import BoardChroniclePatch
import PortCueSettledLedger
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
structure Surge (n k:Nat) (d d':Record) (V W:PortPrefix.Book F P) : Prop where
  extend : Extends V W
  queries : W.log.queries.length ≤ V.log.queries.length+42*PortBill.physical n+10*k*PortBill.physical n
  batches : FiveBill.touches W.log.edits ≤ FiveBill.touches V.log.edits+PortBill.physical n
  adds : FiveStoreBudget.adds W.log.edits+reward d ≤ FiveStoreBudget.adds V.log.edits+reward d'+3
  clear : forced W.log.edits=forced V.log.edits
  internal : W.log.inner=V.log.inner

theorem Surge.simple (p:Action n d d' V W) : Surge n k d d' V W :=
  ⟨p.extend,Nat.le_trans p.queries (Nat.le_add_right _ _),p.batches,p.adds,p.clear,p.internal⟩

theorem Surge.patch (p:Patch J (PortBill.physical n) es) (ok:J+reward d≤reward d'+3)
    (same:W.initial=V.initial) (ed:W.log.edits=V.log.edits++es)
    (reads:V.log.queries<+:W.log.queries)
    (cost:W.log.queries.length ≤ V.log.queries.length+42*PortBill.physical n+10*k*PortBill.physical n)
    (outer:V.log.outer<+:W.log.outer) (inner:W.log.inner=V.log.inner) :
    Surge n k d d' V W := by
  refine ⟨⟨same.symm,⟨es,ed.symm⟩,reads,outer,?_⟩,cost,?_,?_,?_,inner⟩
  · rw [inner];exact List.prefix_refl _
  · rw [ed]
    simp only [FiveBill.touches,List.map_append,List.sum_append_nat]
    exact Nat.add_le_add_left p.graft _
  · rw [ed]
    simp only [FiveStoreBudget.adds,List.map_append,List.sum_append_nat]
    have a:=p.amount
    unfold FiveStoreBudget.adds at a
    omega
  rw [ed]
  have a:=p.routine
  unfold forced at *
  simp only [List.map_append,List.sum_append_nat,a,Nat.add_zero]

theorem Surge.further (sweep:Patch 0 (PortBill.physical n) es)
    (p:Patch J 0 fs) (ok:J+reward d≤reward d'+3)
    (same:W.initial=V.initial) (ed:W.log.edits=(V.log.edits++es)++fs)
    (reads:V.log.queries<+:W.log.queries)
    (cost:W.log.queries.length ≤ V.log.queries.length+42*PortBill.physical n+10*k*PortBill.physical n)
    (outer:V.log.outer<+:W.log.outer) (inner:W.log.inner=V.log.inner) :
    Surge n k d d' V W := by
  rw [List.append_assoc] at ed
  have pay:=sweep.concat p
  rw [Nat.zero_add,Nat.add_zero] at pay
  exact Surge.patch pay ok same ed reads cost outer inner

theorem Reserve.next (p:Reserve u d rank V) (prior:Cash u d rank V)
    (act:Surge u.n k d d' V W)
    (calls:W.log.outer.length≤V.log.outer.length+1)
    (drop:dust d'+k≤dust d) (r:rem<rank) :
    Cash u d' rem W ∧ Reserve u d' rem W := by
  have supply:=p.funded r drop act.queries
  refine ⟨⟨supply.queries,?_,?_,act.clear.trans prior.clear,?_,
    act.internal.trans prior.internal⟩,supply⟩
  · have more:=Nat.mul_le_mul_right (PortBill.physical u.n) r
    rw [Nat.succ_mul] at more
    have x:=act.batches
    have y:=prior.batches
    omega
  · have x:=act.adds
    have y:=prior.inserts
    omega
  have x:=prior.calls
  omega

theorem Reserve.pulse (p:Reserve u d rank V) (prior:Cash u d rank V)
    (jrn:Journal sc u V pts)
    (act:Surge u.n k d d' V W)
    (same:W.log.outer=(put V clock.shot).log.outer)
    (prev:Tail sc pts clock.s) (area:∀i∈clock.s.desk.shelf.axes,i<PortBill.physical u.n)
    (nonneg:∀t,clock.cap=some t→0≤t) (fire:clock.timed sc=some δ)
    (path:Adjust sc (clock.s.tick δ) l₀)
    (decrease:rem<rank) (drop:dust d'+k≤dust d)
    (post:Active u z v d' label) (legal:u.Legal)
    (stored:∃t,FiveStoreBudget.run (FiveBound.width u.n)
      (FiveStore.initial W.initial) W.log.edits=some (t,W.resets)) :
    Reserve u d' rem W ∧ Cash u d' rem W ∧ Journal sc u W (pts++[clock]) ∧ Tail sc (pts++[clock]) l₀ ∧
    Account u.n W ∧ Extends V W ∧ size V<size W ∧ adds W.log.edits≤111*lines u.m u.n+4 := by
  have len:W.log.outer.length=V.log.outer.length+1:=by rw [same];simp [put]
  obtain ⟨cash,supply⟩:=p.next prior act (Nat.le_of_eq len) drop decrease
  have trace:=(jrn.record prev area).still same
  have strict:size V<size W:=by
    have a:=act.extend.edits.length_le
    have b:=act.extend.reads.length_le
    unfold PortPrefix.size
    rw [act.internal]
    omega
  exact ⟨supply,cash,trace,Tail.record _ _ nonneg fire path,cash.account post trace legal stored,
    act.extend,strict,cash.bound post⟩

#print axioms Surge.patch
#print axioms Surge.further
#print axioms Reserve.next
#print axioms Reserve.pulse
end PortChart.Exit.Chronicle
