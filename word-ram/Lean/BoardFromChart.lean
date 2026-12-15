import BoardInside
import BoardReflect
import PortChartCabinet
/-!
# Rebuild chart of an actual normalized Station

The stored charges, memberships, dummy axes, physical matrix and graph
are those of the station, with no added keys or artificial source cuts.
-/
namespace PortChart.Exit.Station
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar
open RebuildMove (bud tip)
open ForestLine (Touch)
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
  {i j k g r e p t d : Nat} {l : Log F P}
  (h : Station sc u s w)
include h

theorem rowOrder : s.desk.shelf.axes.Perm (ends (graph u) ++ ends w.ds) :=
  h.escrow.layout.order.trans (h.armed.ready.table.part.symm.append_right _)

def board (h : Station sc u s w) : RebuildLive.State F (Lex P) where
  w := ⟨graph u,w.sets,w.cs,w.link,h.escrow.unique,
    h.rowOrder.nodup_iff.mp h.armed.ready.live.sparse.1,h.escrow.real,h.escrow.own⟩
  cs := w.cs
  M := s.desk.shelf.M
  p := ⟨w.p,w.q⟩
  nd := h.escrow.unique
  keys := List.Subset.refl _

theorem chart (same : l.desk = s.desk) : BoardCalendar.Charted l h.board := by
  refine ⟨?_,?_,?_,?_⟩ <;> rw [same]
  · exact h.rowOrder
  · rfl
  · rw [h.escrow.layout.1]
    exact List.Perm.refl _
  · rw [h.escrow.layout.2]
    exact List.Perm.refl _

theorem boardValid : RebuildPrices.Feasible h.board.w h.board.cs h.board.M h.board.p := by
  refine ⟨h.board.keys,h.escrow.unique,?_,h.escrow.ledger.nonneg,h.escrow.ledger.dual,h.escrow.due⟩
  intro i j eq
  obtain ⟨left,right⟩ := Shelf.places h.armed.ready.live.sparse (show Touch s.desk.shelf.M i j from .inl eq)
  exact ⟨h.rowOrder.mem_iff.mp left,h.rowOrder.mem_iff.mp right⟩

theorem aligned (cab : Cabinet s w) : Coherent h.board.w h.board.cs := by
  refine ⟨cab.top.lam,?_⟩
  intro i mi j mj ne
  exact Classical.byContradiction (fun v => ne ((h.escrow.own j mj i mi).mp v))

theorem sealed (cab : Cabinet s w) (mk : k∈w.cs) : Seal h.board k := by
  obtain ⟨link,c⟩ := cab.kept _ mk
  refine ⟨link,?_⟩
  split at c
  · right
    intro j _ ne out
    exact Classical.byContradiction (fun nz => ne (c j out nz))
  · left
    intro i _ ne out
    exact Classical.byContradiction (fun nz => ne (c i out nz))

theorem border (cab : Cabinet s w) (mk : k ∈ w.cs) (zero : w.q k = 0) :
    Border (retired h.board k mk) h.board k :=
  RebuildRetire.border mk h.boardValid (h.aligned cab) (h.sealed cab mk) zero

#print axioms board
#print axioms chart
#print axioms boardValid
#print axioms border
end PortChart.Exit.Station
