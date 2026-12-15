import BoardDoor
import ForestWalkCut
/-!
The gate-deleted old word is a square bipartite chart with one
unrestricted nonzero matching. In particular the adjugate decoder
computes (without Classical.choose) precisely the required BR4 map.
This is a dense reference reader, not a cost claim for the decoder.
-/
namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar ParityBR ParitySenderCuts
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

open ParityNonzero

theorem copyMate {G : Graph Nat} {live : Nat → Prop} {m n : Nat → Nat}
    (M : Match G live m) (eq : ∀ i, live i → n i=m i) : Match G live n where
  maps := by intro i mi;rw [eq i mi];exact M.maps i mi
  inv := by intro i mi;rw [eq i mi,eq _ (M.maps i mi)];exact M.inv i mi
  non := by intro i mi;rw [eq i mi];exact M.non i mi
  edge := by intro i mi;rw [eq i mi];exact M.edge i mi
  tight := by
    intro c hc i j p q
    rw [eq i p.1] at p
    rw [eq j q.1] at q
    exact M.tight c hc _ _ p q

def doorRead (z : ForestLine.Executable.Shelf F) (L : List Nat) (g : Nat) :=
  let cells := L.erase g
  ForestSquare.recover z.M (z.chosenRows cells) (z.chosenCols cells)

variable [Std.IsLinearOrder P] [OrderedAdd P]
variable {h} (v : Door h k L)
include v

theorem Door.mate :
    Match (w.wires s.desk) (stays L (· = Y)) (doorRead s.desk.shelf L Y) := by
  let z := s.desk.shelf
  let R := L.erase Y
  have nd := v.nd.erase Y
  have sub : R ⊆ z.axes := fun i mi => h.rowOrder.mem_iff.mpr
    (v.reach _ (List.mem_of_mem_erase mi)).1
  have sp := h.armed.ready.live.sparse
  have part : R.Perm (z.chosenRows R ++ z.chosenCols R) := by
    rw [Shelf.rowList,Shelf.colList]
    exact ParityBare.parts (B:=z.rows) (N:=z.cols) sub sp.1 nd
  have nov := part.nodup_iff.mp nd
  have equal : stays L (· = Y) = (fun i => i∈z.chosenRows R ++ z.chosenCols R) := by
    funext i
    exact propext (Iff.trans (show stays L (· = Y) i ↔ i∈R by
      rw [show R=L.erase Y by rfl,v.nd.mem_erase_iff];exact and_comm) part.mem_iff)
  have old := v.unique
  rw [equal] at old ⊢
  obtain ⟨m,matched,only⟩ :=
    ParityAugment.forced h.escrow.support (Shelf.exactRectangle sp R) nov old
  exact copyMate matched (ForestSquare.recoverEq nov only)

#print axioms Door.mate
end PortChart.Exit.Station
