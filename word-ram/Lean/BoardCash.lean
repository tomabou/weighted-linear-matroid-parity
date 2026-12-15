import BoardFullShift
/-!
Post-clock accounting for the two deterministic settlement cases.
The only stored data on a center are its word and the exposed child
rosters. The child membership function is recovered from old cuts.
-/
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


variable [DecidableEq P]
def cash (h : Station sc u s w) (l : Log F P) (k : Nat) (mk : k∈w.cs)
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
  Settlement.done (log.shade cells) names cells ledger (l.remaining b k mk q xs) xs sender p t d

include h
omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem cashSpent :
    (h.cash l k mk δ L routes mate t d).spent =
    h.wants (Prior) k mk δ L (Key) (Pack) mate := by
  unfold cash
  simp only [Settlement.spentDone,Log.present (s:=l) (b:=h.shiftBoard δ) (k:=k) (m:=mk) (δ:=δ)]
  rfl

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem cashKids :
    (h.cash l k mk δ L routes mate t d).kids =
    h.paidKids l k mk δ L (Key) (Pack) mate := by
  unfold cash
  simp only [Settlement.kidsDone]
  rfl

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem payable {a0 : Settlement F P} (adj : Adjust sc (l.tick δ) ((Prior).tick δ))
    (paid : a0.Sound sc u (Prior) δ) :
    a0.Sound sc u l δ :=
  ⟨paid.mounted,⟨.thenDo adj paid.fees.history,paid.fees.live,paid.fees.idle,
    Desk.released (fun _ m=>List.mem_append.mp (paid.fees.idle m)),paid.fees.distinct⟩⟩

#print axioms cash
#print axioms cashSpent
#print axioms cashKids
#print axioms payable
end PortChart.Exit.Station
