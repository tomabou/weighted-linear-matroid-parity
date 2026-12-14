import BoardCashActual
/-!
The whole release operation: use the minimizing real cut, extract the
old matching, correct the ledger, open, shade and optionally clip.
A success value is mandatory for every positive cap payment. No
noncomputable choice is used to build the returned witness.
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
def disburse (h : Station sc u s w) (l : Log F P)
    (a : Diary) (routes : Nat→List Nat) (δ : Lex P) (t d : Nat) : Option (Settlement F P) :=
  match w.winner s.desk s.mark with
  | none => none
  | some k =>
    if m : k∈w.cs then
      let base := bud h.board.w k
      let L := a.I base
      let read := doorRead s.desk.shelf L (s.desk.s.entry base)
      some (h.cash l k m δ L routes read t d)
    else none

structure Shelved (h : Station sc u s w) (a : Diary) (routes : Nat→List Nat) : Prop where
  cards : Cards u s w a
  back : ∀ k∈w.cs, w.falling s.desk s.mark k=true →
    a.J (bud h.board.w k)=[bud h.board.w k] ∧
    Registered h k (splitKey u w k) (splitPool u w k routes)

variable [LT P] [Std.LawfulOrderLT P]
include h even
set_option maxHeartbeats 1100000 in
theorem disburse_read (same : l.desk=s.desk) (free : Free u s.desk s.mark)
    (stock : SleepingStock s w) (data : Shelved h a routes)
    (closed : Closed s.desk.s.g s.desk.shelf.M)
    (timed : s.desk.timed (w.cap s.desk s.mark) sc=some δ) (pos : 0<δ)
    (paid : w.cap s.desk s.mark = some (δ+δ))
    (names : ∀ v,h.disburse l a routes δ t d=some v → v.spent=true→l.FreePair t d) :
    ∃ v, h.disburse l a routes δ t d=some v ∧ v.Sound sc u l δ := by
  obtain ⟨k,selected,m,pay,price⟩ := Books.capRead paid
  obtain ⟨exit,stored⟩ := data.back k m pay
  have v := h.door m pay data.cards exit
  simp only [disburse,selected,dite_eq_left m] at names ⊢
  refine ⟨_,rfl,?_⟩
  exact h.cashActual m pay even routes same free stock closed timed pos data.cards
    price exit stored v.mate (names _ rfl)

#print axioms disburse
#print axioms disburse_read
end PortChart.Exit.Station
