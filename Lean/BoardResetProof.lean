import BoardNow
import BoardPortAgain
/-!
Zero-price erasure removes a key, not an ancestor relation. Every
surviving raw height remains an upper bound on the new true ledger.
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
variable {δ : Lex P} {q : Tiles} {graph0 : ParityBR.Graph Nat} {xs : Legs}
  {children : Nat→Bool}
  (same : (l.tick δ).desk=s.desk)
  (u0 : Calibration l h.board k r g mk sc δ) (lay : Inside q graph0 h.board k g)
  (run : Thread (l.before h.board δ) h.board k g r mk sc δ q pool e p xs)
local notation "Z" => (l.openArm h.board k mk δ q pool r p xs)
local notation "B" => (s.desk.s.g.block D)
local notation "Tag" => (remarks l D s.mark q pool (occupied w k q.key))
include h mk pay same


omit h mk pay same [IntModule P] [LE P] [DecidableLE P] in
theorem orderedAfter (k : Nat) (h : Topology w) : Topology (forgetKey w k) := by
  refine ⟨fun i m j n=>h.lam i (List.mem_of_mem_erase m) j (List.mem_of_mem_erase n),?_⟩
  exact h.order.sublist (List.erase_sublist.reverse)


omit pay in
include u0 in
theorem ceilingAfter (prior : Ceiling s.desk w) : Ceiling (Z).desk (forgetKey w k) := by
  intro i mi
  have child := (u0.activePanel (p:=p) (xs:=xs) (q:=q) (pool:=pool)).mem_iff.mp mi
  have before := h.rowOrder.mem_iff.mpr (insidePanel u0.br.toExt child)
  have fee : (Z).desk.s.g.h i=(l.tick δ).desk.s.g.h i :=
    congrFun (Thread.heights (s:=l) (b:=h.board) (m:=mk) (δ:=δ)
      (q:=q) (pool:=pool) (r:=r) (p:=p) (xs:=xs)) i
  have price := BoardHeight.extend u0.br child
  rw [fee,same]
  change BoardHeight.h (retired h.board k mk) i ≤ _
  rw [←price]
  exact prior _ before

#print axioms orderedAfter
#print axioms ceilingAfter
end PortChart.Exit.Station
