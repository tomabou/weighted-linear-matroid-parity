import PortPackMatrix
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortGauge.Trim.Pack
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical flags Raw
open PortBill (physical)
open PortController (span grand)
open PortPivot (Bid)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open StencilPort (header)
open PortChart.Replay (Untouched hop jumped hopRun)
open PortChart.Exit (Harvest Books reserve rack)
open PortChart.Exit.Reopen (tip bud)
open PortChart.Exit.Compact (Alias axis cut chart accounts capacity Indexed Ribbon address)
open PortChart.Exit.Reopen.Gauge.Heritage (post)
open Reroll (control Same)
open Form (Raw)
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {q : Bid}
    {x y z : Ctrl F P} {s : Store F} {a : Alias} {h : Harvest F P}
    {i j k d l n m o : Nat} {N T U M V B X Y W Z D E J R K S : Nat}
    {g : ForestLine.Executable.Shelf F} {w : Books P} {p : Region}
    {L G H A rs cs ks : List Nat} {routes : Nat→List Nat} {side : Bool}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
variable [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]

theorem startRun (legal : u.Legal) (r : h.Restart sc u routes)
    (old : Closed t u q h p routes x s) :
    ∃y,Runs sc u (materialize t) x y (scale (physical u.n)+Reroll.cost t u.n) ∧
      Prepared t u p x y (axis (span u) (reserve h.board)) (post h routes) := by
  have layout:=r.tour.toLayout
  have ord:=old.last.place
  have set:=ord.order
  have c:=ord.queue
  have d:=ord.mask
  have a:=Reroll.orderBound legal t
  have z : queueBase t u+2*physical u.n≤control t u.n := a.2.1
  have rows : (post h routes).rows=(rack h.board).rows := by
    rw [ForestLine.Executable.Shelf.rows,layout.realB,layout.spareD];rfl
  have cols : (post h routes).cols=(rack h.board).cols := by
    rw [ForestLine.Executable.Shelf.cols,layout.realN,layout.spareE];rfl
  have names : Indexed (span u) (post h routes) (reserve h.board) :=
    Indexed.station r.present.base r.present.even
  have full:=old.last.room
  refine mappedRun sc old.last.ctrl old.banks.manifest r.present.even (by omega)
    (by rw [rows,ord.split]) (by rw [cols,ord.close])
    (by omega) (by omega) (by omega) (by omega) names old.scene.live old.scene.size
    r.present.base.armed.ready.live.sparse old.scene.matrix ?_
  rw [layout.axes]
  exact old.last.raw

theorem Prepared.motion (k : Prepared t u p x y a g)
    (legal : u.Legal) (ord : Placement t u h.board p) (top : p.A≤x.index (header t+1)) :
    Words x (control t u.n) p→Words y (control t u.n) p := by
  have low : p.U+2*physical u.n≤control t u.n := by
    rw [ord.queue];exact (Reroll.orderBound legal t).2.1
  have hi:=ord.order
  have grow:=k.grown
  have bound : Deck.key t u.n≤control t u.n := by unfold Reroll.control;omega
  have e (i : Nat) (m : i≤15) : y.index (control t u.n+i)=x.index (control t u.n+i) :=
    k.keep _ (by omega) (by omega) (by omega) (by omega) (by omega)
  intro p₁
  exact ⟨(e 0 (by decide)).trans p₁.start,
    (e 1 (by decide)).trans p₁.stop,
    (e 2 (by decide)).trans p₁.old,
    (e 3 (by decide)).trans p₁.mask,
    (e 4 (by decide)).trans p₁.rows,
    (e 5 (by decide)).trans p₁.cols,
    (e 6 (by decide)).trans p₁.boundary,
    (e 7 (by decide)).trans p₁.labels,
    (e 8 (by decide)).trans p₁.colLabels,
    (e 9 (by decide)).trans p₁.endLabels,
    (e 10 (by decide)).trans p₁.signed,
    (e 11 (by decide)).trans p₁.cache,
    (e 12 (by decide)).trans p₁.queue⟩

#print axioms startRun
#print axioms Prepared.motion
end PortGauge.Trim.Pack
