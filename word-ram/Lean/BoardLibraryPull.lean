import BoardLibraryPay
import PortLibraryHot
/-! Closure of the signed positive cap branch, including the true
post-clock hidden-word table, on the very same deterministic readout. -/
namespace PortChart.Exit
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ForestLine.Executable BoardCalendar PortPivot BoardWalk ParitySenderTrack ParityGrowthFork ParityUnits
open Reopen.Gauge (Corresponds PositionFrame Docket)
open Reopen.Gauge.Mixed (Folios)
open Reopen.Gauge.Stack (extend)
open ForestLine.Executable.Desk (Response)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {l z : Log F P} {δ : Lex P} {xs : Legs}
  {r p t d i j k : Nat} {pool : Nat→Roster} {mark : Nat→Option Nat} {kids : List Nat}
  {routes : Nat→List Nat} {c : Cutout}

variable {storage : Nat→Nat→List Nat}

namespace Pocket

theorem Prepared.complete {a : Pocket F P} (ready : a.Prepared sc u storage) :
    Library u a.result.front a.result.book a.pages storage := by
  obtain ⟨z,flags,slots,books,kids,path,i,j,t,d,routes,prior,app,
    rfl,rfl,lib,tree,off,paid,fr⟩ := ready
  apply filed lib
  intro signal
  exact lib.forced app signal tree Log.closedStem off (fr signal) paid

#print axioms Prepared.complete
end Pocket
end PortChart.Exit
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
variable {storage : Nat→Nat→List Nat} (lib : Library u s w routes storage)
local notation "Notes" => (signedNotes s.desk s.mark (indexWords s w storage))
local notation "List0" => (Diary.I (Notes) D)
local notation "Read" => (doorRead s.desk.shelf (List0) Y)
local notation "Paid" => (forgetKey (Next) k)
set_option maxHeartbeats 4900000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false



include h even same free stock closed timed pos prior both lib
theorem pullLibrary
    (paid : w.cap s.desk s.mark = some (δ+δ))
    (names : ∀ v,h.disburse l (Notes) routes δ t d=some v → v.spent=true→l.FreePair t d) :
    ∃ k ∈ w.cs, w.winner s.desk s.mark=some k ∧ w.falling s.desk s.mark k=true ∧
      (Next).q k=0 ∧
      ∃ v,h.pull l (Notes) routes δ t d=some v ∧
        h.disburse l (Notes) routes δ t d=some v.result ∧ v.result.Sound sc u l δ ∧
        v.Split sc u (forgetKey (Next) k) routes t d ∧ v.Indexed sc u (forgetKey (Next) k) routes ∧
        Library u v.result.front v.result.book v.pages (h.refill l routes δ t storage) ∧
        ∀j∈w.cs.erase k,h.refill l routes δ t storage j=storage j := by
  obtain ⟨k,m,selected,pay,zero,v,hit,recall,ready,split,positions,table⟩ :=
    h.pullReady even routes same free stock closed timed pos prior both lib paid names
  exact ⟨k,m,selected,pay,zero,v,hit,recall,ready,split,positions,table.complete,
    fun _ mj=>h.refillKeeps routes selected mj⟩

#print axioms pullLibrary
end PortChart.Exit.Station

