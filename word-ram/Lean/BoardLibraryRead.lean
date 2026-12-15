import BoardLibraryLedger
/-! Executable companion to Station.pull. It consults the same winner
and itinerary as the signed release and uses only recorded word rows. -/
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

variable {storage : Nat→Nat→List Nat} (lib : Library u s w routes storage)

def withVolumes (h : Station sc u s w) (l : Log F P) (k : Nat) (mk : k∈w.cs)
    (δ : Lex P) (L : List Nat) (routes : Nat→List Nat) (mate : Nat→Nat) (t : Nat) (storage : Nat→Nat→List Nat) :=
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
  Pocket.shelve ⟨(log.shade cells).desk,names,cells⟩ ledger xs sender p t storage

def refill (h : Station sc u s w) (l : Log F P)
    (routes : Nat→List Nat) (δ : Lex P) (t : Nat) (storage : Nat→Nat→List Nat) :=
  match w.winner s.desk s.mark with
  | none => storage
  | some k =>
    if m : k∈w.cs then
      let base := bud h.board.w k
      let L := (signedNotes s.desk s.mark (indexWords s w storage)).I base
      let read := doorRead s.desk.shelf L (s.desk.s.entry base)
      h.withVolumes l k m δ L routes read t storage
    else storage

include h
theorem refillKeeps (win : w.winner s.desk s.mark=some k) (mj : j∈w.cs.erase k) :
    h.refill l routes δ t storage j=storage j := by
  by_cases m : k∈w.cs
  · simp only [refill,win,dite_eq_left m,withVolumes]
    exact Pocket.untouched (w:=forgetKey (Next) k) mj
  simp only [refill,win,dite_eq_right m]

include closed timed pos lib in
theorem clockLibrary :
    let next := h.advance closed timed pos
    Library u next.freshen (Next) routes storage := by
  have clock := lib.clock h δ
  exact clock.same rfl rfl rfl (fun _ p=>p) (fun _ _ _ _ _ _ _=>rfl)

#print axioms refillKeeps
#print axioms clockLibrary
end PortChart.Exit.Station
