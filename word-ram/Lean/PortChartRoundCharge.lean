import PortChartRoundKids
namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine RebuildBorderShape RebuildRep BoardCalendar ParityBR ParitySenderCuts BoardWalk
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {i j k g r e p t d : Nat} {l : Log F P} {a : Diary} {L : List Nat}
  (h : Station sc u s w) (mk : k∈w.cs) (pay : w.falling s.desk s.mark k = true)
local notation "D" => (bud h.board.w k)
local notation "T" => (tip h.board.w k)
local notation "A" => s.desk.s
local notation "Y" => (s.desk.s.entry D)
local notation "W" => (w.wires s.desk)
variable {key mate : Nat → Nat} {pool : Nat → Roster}
open PortController
variable {δ : Lex P} [Std.IsLinearOrder P] [OrderedAdd P]
  (even : u.m%2=0) (routes : Nat→List Nat)
local notation "Next" => (w.tick s.desk s.mark δ)
local notation "Q" => (bookTiles L T Y key pool mate)
local notation "R" => (father s.desk D)
local notation "Prior" => (l.before (h.shiftBoard δ) δ)
local notation "Key" => (splitKey u w k)
local notation "Pack" => (splitPool u w k routes)
open RebuildGeometry (slot)

open Reopen.Gauge.Mixed (Folios)
variable [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
  (same : l.desk=s.desk) (free : Free u s.desk s.mark)
  (stock : SleepingStock s w)
  (closed : Closed s.desk.s.g s.desk.shelf.M)
  (timed : s.desk.timed (w.cap s.desk s.mark) sc=some δ) (pos : 0<δ)
  {xs : Nat→List Nat} (words : WordReserve u s w xs)
  (prior : Folios sc u s w routes) (both : Double s.desk.shelf w)
local notation "Notes" => (signedNotes s.desk s.mark xs)
local notation "List0" => (Diary.I (Notes) D)
local notation "Read" => (doorRead s.desk.shelf (List0) Y)
local notation "Paid" => (forgetKey (Next) k)
set_option maxHeartbeats 4900000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false


variable {f : FiveRoundsLedger.Family} {label : Nat→Nat}
include h even same stock closed timed pos mk pay in
theorem cashSlots (price : w.q k+w.q k=δ+δ)
    (place : Chronicle.Placement u w f label) :
    ∃Ys:List Nat,(h.cash l k mk δ L routes mate t d).kids.length=Ys.length ∧
      Ys.Nodup ∧ ∀y∈Ys,Chronicle.Names u w label k y := by
  rw [h.cashKids]
  have next := h.advance closed timed pos
  obtain ⟨_,_,clean,cal⟩ :=
    h.paidRefresh same stock.cab stock.vault stock.prior closed timed pos mk pay price
  let request := bookTiles L T Y (Key) (Pack) mate
  have paid := h.paidStock next stock
  have car : Carriers h k := by
    intro i mi active ax
    have acts := next.refreshed.carriers (q:=request) (pool:=(Pack)) (xs:=[]) (p:=0)
      mk pay even clean cal paid.cab.top
    rcases acts i mi active ax with flat|⟨j,n⟩
    · exact .inl ⟨flat.small,flat.keys,flat.bare⟩
    exact .inr ⟨j,n.key,n.owned,n.home,n.clear⟩
  let b := h.shiftBoard δ
  let xs := itinerary request b k Y R mk
  let Ls := l.remaining b k mk request xs
  have nd : Ls.Nodup:= (List.nodup_append.mp
    (Log.separate (s:=l) (b:=b) (k:=k) (m:=mk) (q:=request) (xs:=xs))).2.1
  apply place.charge (base:=l.offset) nd
  intro z mz
  obtain ⟨⟨i,mi,own,id⟩,_⟩:= Log.enters.mp mz
  have axis:= (cal.activePanel (q:=request) (pool:=(Pack)) (p:=0) (xs:=[])).mem_iff.mpr mi
  have before:= (next.refreshed.hereAfter mk cal).mp axis
  have prev : i∈h.board.w.panel:= h.rowOrder.mem_iff.mp before.1
  have on : w.sets k i=true:= (next.refreshed.slotAfter mk pay cal axis).mpr (by
    rw [same] at own
    exact own)
  have nt : i≠T := fun e=>before.2 (e.symm ▸ RebuildMove.tipSlot _ k)
  exact ⟨(Key) i,h.splitCode mk even stock.cab.top car prev on nt,id⟩

#print axioms cashSlots
end PortChart.Exit.Station

namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable
open ParityDefect (defect)
open ParityBridge (Basis)
open PortPivot (normalized)
open Reopen Reopen.Gauge Reopen.Gauge.Heritage Reopen.Gauge.Mixed
open PortController (span)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
set_option maxRecDepth 7000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {xs routes : Nat→List Nat} {h : Harvest F P} {i j : Nat} {storage : Nat→Nat→List Nat}
variable {z : Frontline F P} {b : Books P} {k t d : Nat} {δ : Lex P}
open ParityGuard (Closed)
open ParityGuard ParityBud ParitySenderTrack BoardCalendar
open Station (forgetKey)
variable {l : Log F P} {q : Pocket F P} {r : Nat} {c : Cutout}

variable {a : RoundState sc u s w routes storage}
theorem RoundState.Release.kids {f : FiveRoundsLedger.Family} {label : Nat→Nat}
    (old:RoundState.Release a l δ t d k q)
    (event:RoundState.Trigger a δ) (same:l.desk=s.desk)
    (place : Chronicle.Placement u w f label) :
    ∃Y:List Nat,q.result.kids.length=Y.length ∧ Y.Nodup ∧
      ∀y∈Y,Chronicle.Names u w label k y := by
  have st:=a.mounted.st
  have take:=old.paidOut
  simp only [Station.disburse,old.selected,dite_eq_left old.mature.1,Option.some.injEq] at take
  rw [←take]
  exact st.cashSlots old.mature.1 old.mature.2.1 a.even routes same a.mounted.stock
    event.closed event.timed event.pos old.mature.2.2 place

#print axioms RoundState.Release.kids
end PortChart.Exit
