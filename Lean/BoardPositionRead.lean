import BoardPositionLedger
/-! Executable cap branch carrying the dormant dictionary. The exact
outcome projected onto the previous calendar agrees with disburse for
all inputs, not just successful choices. -/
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

def withPages (h : Station sc u s w) (l : Log F P) (k : Nat) (mk : k∈w.cs)
    (δ : Lex P) (L : List Nat) (routes : Nat→List Nat) (mate : Nat→Nat) (t d : Nat) :=
  let b := h.shiftBoard δ
  let base := bud h.board.w k
  let gate := s.desk.s.entry base
  let sender := father s.desk base
  let key := splitKey u w k
  let pool := splitPool u w k routes
  let q := bookTiles L (tip h.board.w k) gate key pool mate
  let p := (orient b k sender gate (q.mate q.t) mk).2
  let xs := itinerary q b k gate sender mk
  let log := (l.settle b δ).openNow b k mk q pool sender p xs
  let cells := dictionary s w k q pool
  let names := remarks l base s.mark q pool (occupied w k key)
  let ledger := forgetKey (w.tick s.desk s.mark δ) k
  Pocket.put (log.shade cells) names cells ledger (l.remaining b k mk q xs) xs sender p t d routes
def pull (h : Station sc u s w) (l : Log F P)
    (a : Diary) (routes : Nat→List Nat) (δ : Lex P) (t d : Nat) : Option (Pocket F P) :=
  match w.winner s.desk s.mark with
  | none => none
  | some k =>
    if m : k∈w.cs then
      let base := bud h.board.w k
      let L := a.I base
      let read := doorRead s.desk.shelf L (s.desk.s.entry base)
      some (h.withPages l k m δ L routes read t d)
    else none
include h

theorem projected :
    (h.pull l a routes δ t d).map Pocket.result=h.disburse l a routes δ t d := by
  unfold pull disburse
  cases selected : w.winner s.desk s.mark with
  | none => rfl
  | some k =>
    by_cases mk : k∈w.cs
    · simp only [dite_eq_left mk];rfl
    simp only [dite_eq_right mk];rfl

include prior even stock closed timed pos
theorem clockFolios :
    let next := h.advance closed timed pos
    Folios sc u next.freshen (Next) routes := by
  have turn := prior.clock h even stock.cab δ
  exact ⟨⟨turn.correspon.labels,turn.correspon.sign,turn.correspon.owner⟩,
    turn.indexed,turn.stored⟩

omit prior even stock closed timed pos in
include mk pay in
theorem afterEntries :
    (h.withPages l k mk δ (List0) routes (Read) t d).Entries (Paid) routes :=
  Pocket.entries

#print axioms projected
#print axioms clockFolios
end PortChart.Exit.Station
