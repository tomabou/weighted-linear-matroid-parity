import BoardPresent
/-!
# A release on a dormant-aware normalized station

Winner, orientation, gate and parent are deterministic. The archive
requires only old geometry, including the incidence needed to identify
the local child tags. The BR4 matching is read on the old chart, with
no chart-dependent witness supplied to the executing function.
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
  [DecidableEq P]

structure Resident (h : Station sc u s w) (a : Archive) : Prop where
  cards : Cards u s w a.words
  stored : ∀ k∈w.cs, w.falling s.desk s.mark k=true →
    a.words.J (bud h.board.w k)=[bud h.board.w k] ∧
    Stored h.refreshed k (a.words.I (bud h.board.w k)) (a.key k) (a.pool k)

def now (h : Station sc u s w) (l : Log F P) (a : Archive) (δ : Lex P) (t d : Nat) :=
  match w.winner s.desk s.mark with
  | none => (false,l,[])
  | some k =>
    if m : k∈w.cs then
      let b := h.shiftBoard δ
      let startD := bud h.board.w k
      let g := s.desk.s.entry startD
      let L := a.words.I startD
      let q := bookTiles L (tip h.board.w k) g (a.key k) (a.pool k) (h.reader a k)
      l.settledResponse b k m δ q (a.pool k) g (father s.desk startD) t d
    else (false,l,[])

variable [LT P] [Std.LawfulOrderLT P]
include h

set_option maxHeartbeats 900000 in
theorem now_read (a : Archive) (same : l.desk=s.desk) (data : Resident h a)
    (vault : Reserve s.desk s.mark w) (prior : Ceiling s.desk w)
    (closed : Closed s.desk.s.g s.desk.shelf.M)
    (timed : s.desk.timed (w.cap s.desk s.mark) sc=some δ) (pos : 0<δ)
    (paid : w.cap s.desk s.mark = some (δ+δ))
    (names : (h.now l a δ t d).1 = true → l.FreePair t d) :
    let answer := h.now l a δ t d
    SoftRestored l answer.2.1 sc δ answer.2.2 := by
  obtain ⟨k,selected,m,pay,price⟩ := Books.capRead paid
  obtain ⟨exit,stored⟩ := data.stored k m pay
  have v := h.door m pay data.cards exit
  have cab : Cabinet s w := ⟨data.cards.shape,data.cards.secure⟩
  simp only [now,selected,dite_eq_left m] at names ⊢
  rw [Log.settled (s:=l) (b:=h.shiftBoard δ) (k:=k) (m:=m) (δ:=δ)] at names ⊢
  exact h.filledAt m pay same cab vault prior closed timed pos price v stored v.mate names

#print axioms now
#print axioms now_read
end PortChart.Exit.Station
