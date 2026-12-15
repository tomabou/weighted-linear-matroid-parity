import BoardInChild
/-!
# A raw cap event, with arbitrary many interior constituents

All readiness facts refer to the old desk. The roster, labelling,
old word, position of the gate and conditional fresh slots are read
before the first mutation. A matching cache may replace the dense
reader, provided its contents were checked on the *old* chart.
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

def shiftBoard (h : Station sc u s w) (δ : Lex P) :=
  let z := w.tick s.desk s.mark δ
  {h.board with p := ⟨z.p,z.q⟩}

structure Stored (h : Station sc u s w) (k : Nat) (L : List Nat)
    (key : Nat→Nat) (pool : Nat→Roster) : Prop where
  parts : Parts L (tip h.board.w k) key pool (w.wires s.desk)
  label : labeled h k L key pool
  group : Cohort h k key
  roster : ∀ u, cell L (tip h.board.w k) key u → InChild h k key (pool u) u

variable [DecidableEq P]

def wants (h : Station sc u s w) (l : Log F P) (k : Nat) (mk : k∈w.cs) (δ : Lex P)
    (L : List Nat) (key : Nat→Nat) (pool : Nat→Roster) (mate : Nat→Nat) :=
  let gate := s.desk.s.entry (bud h.board.w k)
  let endPt := tip h.board.w k
  let r := father s.desk (bud h.board.w k)
  let b := h.shiftBoard δ
  let q := bookTiles L endPt gate key pool mate
  Log.mustFold (l.reopen b k mk δ q pool gate r).desk
    (orient b k r gate (mate endPt) mk).2 r

def armAt (h : Station sc u s w) (l : Log F P) (k : Nat) (mk : k∈w.cs) (δ : Lex P)
    (L : List Nat) (key : Nat→Nat) (pool : Nat→Roster) (mate : Nat→Nat) (t d : Nat) :=
  let gate := s.desk.s.entry (bud h.board.w k)
  let endPt := tip h.board.w k
  let r := father s.desk (bud h.board.w k)
  l.restore (h.shiftBoard δ) k mk δ (bookTiles L endPt gate key pool mate) pool gate r t d

def paidKids (h : Station sc u s w) (l : Log F P) (k : Nat) (mk : k∈w.cs) (δ : Lex P)
    (L : List Nat) (key : Nat→Nat) (pool : Nat→Roster) (mate : Nat→Nat) :=
  let gate := s.desk.s.entry (bud h.board.w k)
  let endPt := tip h.board.w k
  let r := father s.desk (bud h.board.w k)
  let q := bookTiles L endPt gate key pool mate
  let b := h.shiftBoard δ
  l.remaining b k mk q (itinerary q b k gate r mk)

include h mk pay
theorem armedAt [LT P] [Std.LawfulOrderLT P] (same : l.desk=s.desk) (cab : Cabinet s w)
    (vault : Reserve s.desk s.mark w) (prior : TrueRate s.desk s.mark w)
    (closed : Closed s.desk.s.g s.desk.shelf.M)
    (timed : s.desk.timed (w.cap s.desk s.mark) sc=some δ) (pos : 0<δ)
    (price : w.q k+w.q k=δ+δ)
    (v : Door h k L) (z : Stored h k L key pool)
    (cache : Match (W) (stays L (· = Y)) mate)
    (names : h.wants l k mk δ L key pool mate = true → l.FreePair t d) :
    Restored l (h.armAt l k mk δ L key pool mate t d) sc δ
      (h.paidKids l k mk δ L key pool mate) := by
  have next := h.advance closed timed pos
  obtain ⟨good,a⟩ := h.calibrated same cab vault prior closed timed pos mk pay price
  have lay := z.group.inside h mk pay next price v z.parts cache
  have rig := (v.clock mk pay next).rigid (key:=key) (pool:=pool) (mate:=mate)
  have geo := z.group.intact h mk pay next same (q:=(Q)) rfl
  have f := named (mate:=mate) z.label (fun _ m=>(z.roster _ m).apart)
  have kids : ∀ j∈(Q).units, Child l next.board k (Q) sc (pool j) j := by
    intro j mj
    exact (z.roster j (z.parts.boxed.mp mj)).release h mk pay next same prior price rfl
  exact a.restoreIf good lay rig geo f kids names

#print axioms armedAt
end PortChart.Exit.Station
