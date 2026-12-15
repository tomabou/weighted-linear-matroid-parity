import BoardResetProof
/-!
The actual Schur drop retains the same dummy solve on the remaining
columns and the same real basis. Neither branch of the ensuing internal
walk changes this witness, the physical side tag or the real signs.
-/
namespace BoardCalendar.Log
open Lean.Grind ParityCode ParityGuard ParityPrice ForestLine.Executable BoardWalk
variable {F P : Type} {s : Log F P} {q : Tiles} {pool : Nat → Roster}
  {r : Nat} {xs : Legs}

theorem signs :
    let z := cascade q pool s r xs
    z.desk.s.g.pos=s.desk.s.g.pos ∧ z.desk.s.ls=s.desk.s.ls ∧ z.desk.s.sign=s.desk.s.sign := by
  induction xs generalizing s r with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨i,j⟩ := a
    exact ih (s:=s.wake (pool (q.key i)) r i) (r:=j)
end BoardCalendar.Log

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
variable {δ : Lex P} {q : Tiles} {graph0 : ParityBR.Graph Nat} {xs : Legs}
  {children : Nat→Bool}
  (same : (l.tick δ).desk=s.desk)
  (u0 : Calibration l h.board k r g mk sc δ) (lay : Inside q graph0 h.board k g)
  (run : Thread (l.before h.board δ) h.board k g r mk sc δ q pool e p xs)
local notation "Z" => (l.openArm h.board k mk δ q pool r p xs)
local notation "B" => (s.desk.s.g.block D)
local notation "Tag" => (remarks l D s.mark q pool (occupied w k q.key))
include h mk same


theorem stableSigns :
    (Z).desk.s.g.pos=s.desk.s.g.pos ∧ (Z).desk.s.ls=s.desk.s.ls ∧
      (Z).desk.s.sign=s.desk.s.sign := by
  rw [←same]
  exact Log.signs (s:=l.spread h.board k mk δ q p xs.length) (r:=r) (xs:=xs) (pool:=pool) (q:=q)

theorem axisSubset : (Z).desk.shelf.rows ⊆ s.desk.shelf.rows ∧
    (Z).desk.shelf.cols ⊆ s.desk.shelf.cols := by
  rw [(Thread.table (s:=l) (b:=h.board) (m:=mk) (xs:=xs) (q:=q)
    (δ:=δ) (p:=p) (r:=r) (pool:=pool)).1]
  have row : (l.spread h.board k mk δ q p xs.length).desk.shelf.rows =
      s.desk.shelf.B ++ dr (forgetKey w k).ds := by rw [←same];rfl
  have col : (l.spread h.board k mk δ q p xs.length).desk.shelf.cols =
      s.desk.shelf.N ++ dc (forgetKey w k).ds := by rw [←same];rfl
  rw [row,col,Shelf.rows,Shelf.cols,h.escrow.layout.1,h.escrow.layout.2]
  have sub : (forgetKey w k).ds.Sublist w.ds := List.erase_sublist.map _
  exact ⟨((sub.map Prod.fst).append_left _).subset,((sub.map Prod.snd).append_left _).subset⟩

theorem orientedAfter : (Z).desk.Oriented := by
  obtain ⟨rows,cols⟩ := h.axisSubset (q:=q) (xs:=xs) (pool:=pool) (p:=p) (r:=r) mk same
  rw [Desk.Oriented,(h.stableSigns (q:=q) (xs:=xs) (pool:=pool) (p:=p) (r:=r) mk same).1]
  exact ⟨fun _ mi=>h.armed.ready.side.1 _ (rows mi),fun _ mi=>h.armed.ready.side.2 _ (cols mi)⟩

include u0
theorem groundedAfter :
    (Z).desk.shelf.Grounded (normalized u) u.rows (ends (graph u)) := by
  have base := h.armed.ready.table
  have old : BT1 h.board (normalized u) u.rows s.desk.shelf.B s.desk.shelf.N s.desk.shelf.K := by
    refine ⟨base.part,?_⟩
    have rep := base.table
    rw [h.escrow.layout.1,h.escrow.layout.2] at rep
    exact rep
  have kept := dropRep u0.br old
  have origin := h.originFields (p:=p) (q:=q) (xs:=xs) (pool:=pool) (r:=r) mk same
  refine ⟨?_,?_,?_,h.newSparse mk u0⟩
  · rw [origin.1,origin.2];exact base.part
  · rw [origin.1];exact base.real
  rw [(Thread.table (s:=l) (b:=h.board) (m:=mk) (xs:=xs) (q:=q)
    (δ:=δ) (p:=p) (r:=r) (pool:=pool)).1]
  rw [←same] at kept
  exact kept.2

#print axioms axisSubset
#print axioms groundedAfter
#print axioms orientedAfter
end PortChart.Exit.Station
