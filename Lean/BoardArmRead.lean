import BoardArmSelect
/-!
# From an actual timed cap read to the new calendar

This version takes no matching argument. It reads the old Diary word
and solves the restricted nonzero rectangle. No old gate or parent,
choice of cut, orientation, or route is supplied by the caller.
-/
namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar ParityBR ParitySenderCuts BoardWalk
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
variable {δ : Lex P} [Std.IsLinearOrder P] [OrderedAdd P]
local notation "Next" => (w.tick s.desk s.mark δ)
local notation "Q" => (bookTiles L T Y key pool mate)
local notation "R" => (father s.desk D)

variable [DecidableEq P]
structure Archive where
  words : Diary
  key : Nat→Nat→Nat
  pool : Nat→Nat→Roster

def reader (h : Station sc u s w) (a : Archive) (k : Nat) :=
  let b := bud h.board.w k
  doorRead s.desk.shelf (a.words.I b) (s.desk.s.entry b)

def urgent (h : Station sc u s w) (l : Log F P) (a : Archive) (δ : Lex P) :=
  match w.winner s.desk s.mark with
  | none => false
  | some k =>
    if m : k∈w.cs then h.wants l k m δ (a.words.I (bud h.board.w k))
      (a.key k) (a.pool k) (h.reader a k)
    else false

def respond (h : Station sc u s w) (l : Log F P) (a : Archive) (δ : Lex P) (t d : Nat) :=
  match w.winner s.desk s.mark with
  | none => (l,[])
  | some k =>
    if m : k∈w.cs then
      let L := a.words.I (bud h.board.w k)
      let read := h.reader a k
      (h.armAt l k m δ L (a.key k) (a.pool k) read t d,
        h.paidKids l k m δ L (a.key k) (a.pool k) read)
    else (l,[])

structure Indexed (h : Station sc u s w) (a : Archive) : Prop where
  cards : Cards u s w a.words
  stored : ∀ k∈w.cs, w.falling s.desk s.mark k=true →
    a.words.J (bud h.board.w k)=[bud h.board.w k] ∧
    Stored h k (a.words.I (bud h.board.w k)) (a.key k) (a.pool k)

variable [LT P] [Std.LawfulOrderLT P]
include h

theorem respond_read (a : Archive) (same : l.desk=s.desk) (data : Indexed h a)
    (vault : Reserve s.desk s.mark w) (prior : TrueRate s.desk s.mark w)
    (closed : Closed s.desk.s.g s.desk.shelf.M)
    (timed : s.desk.timed (w.cap s.desk s.mark) sc=some δ) (pos : 0<δ)
    (paid : w.cap s.desk s.mark = some (δ+δ))
    (names : h.urgent l a δ = true → l.FreePair t d) :
    let answer := h.respond l a δ t d
    Restored l answer.1 sc δ answer.2 := by
  obtain ⟨k,selected,m,pay,price⟩ := Books.capRead paid
  obtain ⟨exit,stored⟩ := data.stored k m pay
  have v := h.door m pay data.cards exit
  have cab : Cabinet s w := ⟨data.cards.shape,data.cards.secure⟩
  simp only [respond,urgent,selected,dite_eq_left m] at names ⊢
  exact h.armedAt m pay same cab vault prior closed timed pos price v stored v.mate names

#print axioms respond
#print axioms respond_read
end PortChart.Exit.Station
