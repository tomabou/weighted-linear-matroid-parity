import BoardPaidChild
import BoardWeakScan
/-!
Logical debit and chronology of a cap response after a downward
refresh. Only the freshness of a physically demanded pair is used.
-/
namespace BoardCalendar
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable
  RebuildGeometry RebuildLive RebuildRetire RebuildMachine RebuildBorderShape
  RebuildBorder RebuildDropDual RebuildGraftDual BoardWalk
open RebuildMove (bud tip)
variable {F P : Type} [Field F] [DecidableEq F] [DecidableEq P] [IntModule P] {s z : Log F P}
  {b : RebuildLive.State F (Lex P)} {i j k g r e p t d : Nat} {m : k ∈ b.w.keys}
  {δ : Lex P} [LE P] {sc : Scalars P} {q : Tiles} {G : ParityBR.Graph Nat}
  {pool : Nat → Roster} {xs : Legs} {kids : List Nat}

structure SoftRestored (s z : Log F P) (sc : Scalars P) (δ : Lex P)
    (kids : List Nat) : Prop where
  history : Adjust sc (s.tick δ) z
  live : z.desk.LiveState sc
  idle : z.desk.waiting ⊆ s.desk.waiting ++ kids
  debit : z.desk.stock ≤ s.desk.stock + (2*kids.length+1)
  distinct : (s.desk.waiting ++ kids).Nodup

theorem Restored.lowered (path : Adjust sc (s.tick δ) ((s.before b δ).tick δ))
    (h : Restored (s.before b δ) z sc δ kids) : SoftRestored s z sc δ kids :=
  ⟨.thenDo path (.edits h.history),h.live,h.idle,Desk.released (fun _ m=>List.mem_append.mp (h.idle m)),h.distinct⟩

#print axioms Restored.lowered
end BoardCalendar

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
local notation "Prior" => (l.before (h.shiftBoard δ) δ)

variable [DecidableEq P] [LT P] [Std.LawfulOrderLT P]
include h mk pay

theorem filledAt (same : l.desk=s.desk) (cab : Cabinet s w)
    (vault : Reserve s.desk s.mark w) (prior : Ceiling s.desk w)
    (closed : Closed s.desk.s.g s.desk.shelf.M)
    (timed : s.desk.timed (w.cap s.desk s.mark) sc=some δ) (pos : 0<δ)
    (price : w.q k+w.q k=δ+δ)
    (v : Door h k L) (z : Stored h.refreshed k L key pool)
    (cache : Match (W) (stays L (· = Y)) mate)
    (names : h.wants (Prior) k mk δ L key pool mate = true → l.FreePair t d) :
    SoftRestored l (h.armAt (Prior) k mk δ L key pool mate t d) sc δ
      (h.paidKids l k mk δ L key pool mate) := by
  have next := h.advance closed timed pos
  obtain ⟨good,adjust,_,a⟩ := h.paidRefresh same cab vault prior closed timed pos mk pay price
  have group : Cohort h k key := z.group
  have lay := group.inside h mk pay next price v z.parts cache
  have rig := (v.clock mk pay next).rigid (key:=key) (pool:=pool) (mate:=mate)
  have geo := group.intact h mk pay next same (q:=(Q)) rfl
  have labels : labeled h k L key pool := z.label
  have f := named (mate:=mate) labels (fun _ m=>(z.roster _ m).apart)
  have kids : ∀ j∈(Q).units, Child (Prior) next.board k (Q) sc (pool j) j := by
    intro j mj
    exact h.ledgerChild mk pay next same price (z.roster j (z.parts.boxed.mp mj)) rfl
  exact Restored.lowered adjust (a.restoreIf good lay rig geo f kids names)

#print axioms filledAt
end PortChart.Exit.Station
