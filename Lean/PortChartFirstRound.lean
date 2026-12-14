import PortChartPositionSearch
import PortChartGaugeCarry
import PortChartRackRoots

/-! The deterministic post-launch augmentation, its genuine search
trace and both retained chart dictionaries, and the repaired restarted
desk all refer to the same Harvest. Provision of the birth construction
is the sole remaining hypothesis of this bridge. -/
namespace PortChart.Exit.Reopen.Gauge
open Lean.Grind ParityCode ParityPrice ForestLine.Executable Heritage
open ParityDefect (defect)
open ParityBridge (Basis)
open PortPivot (normalized)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3700000
set_option maxRecDepth 6500

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P} {w : Books P}
  {xs : Nat→List Nat} {routes : MapBook}

structure Reentered (sc : Scalars P) (u : Input F P) (s : Frontline F P) (w : Books P)
    (h : Harvest F P) (routes : MapBook) : Prop where
  source : h.Sound sc u s w
  busy : h.Busy u
  positions : PositionedAll sc u h.front.desk.shelf h.ledger
  entries : ∀k∈h.ledger.cs,Settled sc u h.front.desk.shelf h.ledger routes k
  words : NewWords sc u h routes
  station : Station sc u
    (stage u (post h routes) (reserve h.board) h.front.desk.s.origin (nextRoutes h routes))
    (reserve h.board)
  free : Free u
    (stage u (post h routes) (reserve h.board) h.front.desk.s.origin (nextRoutes h routes)).desk
    (stage u (post h routes) (reserve h.board) h.front.desk.s.origin (nextRoutes h routes)).mark
  roots : Roots sc u
    (stage u (post h routes) (reserve h.board) h.front.desk.s.origin (nextRoutes h routes))
  labels : Corresponds u
    (stage u (post h routes) (reserve h.board) h.front.desk.s.origin (nextRoutes h routes)).desk
  basis : (post h routes).B=h.board.B'
  drops : defect s.desk.shelf.B (graph u)=defect (post h routes).B (graph u)+2
  finished : ∀k∈(reserve h.board).cs,
    Settled sc u (post h routes) (reserve h.board) (nextRoutes h routes) k
  tour : Tour sc u (reserve h.board) (selector h) (rack h.board) (post h routes) (reserve h.board).cs.reverse

theorem firstRound (mkChart : PositionConstruct sc u)
    (base : OpenPhase sc u s w) (clear : Sweeper.Clear s) (cab : Cabinet s w)
    (paid : w.paidAll) (roots : Roots sc u s)
    (p : PositionSearch sc u s w xs) (cache : Stack.Holds sc u s w routes) :
    Reentered sc u s w (harvest sc s w xs) (Stack.trace sc s w routes) := by
  let h := harvest sc s w xs
  let rs := Stack.trace sc s w routes
  have sound : h.Sound sc u s w := harvestSound base clear cab paid p.2.1.wards
  have busy : h.Busy u := harvestBusy base clear cab paid p.2.1
  have old : PositionedAll sc u h.front.desk.shelf h.ledger :=
    (positionSearchRun mkChart base clear cab paid p).2.2
  have entries : ∀k∈h.ledger.cs,Settled sc u h.front.desk.shelf h.ledger rs k :=
    (Stack.carried base clear cab paid p.1 cache).2
  have words : NewWords sc u h rs := positionedWords sound busy old
  obtain ⟨st,free,root,eq,tour⟩ := Heritage.reenter sound busy entries words base roots
  refine ⟨sound,busy,old,entries,words,st,free,root,Corresponds.restart _ _ _,eq,?_,
    Heritage.manifest sound busy entries words,tour⟩
  rw [eq,←sound.old]
  exact sound.exact.2.1

variable {T : TensorBlocks.Table} {D : Job F P} {program : PortChart.Cmd} {y : Ctrl F P}

theorem actualLaunch (boot : PortWeighted.Started T program D y)
    (mkChart : PositionConstruct D.sc D.u) :
    let s := PortLaunch.frontline D.u D.sc T y
    let w := initial D.u y
    Reentered D.sc D.u s w (readHarvest T D.u D.sc y) (Stack.trace D.sc s w (fun _=>[])) := by
  let s := PortLaunch.frontline D.u D.sc T y
  let w := initial D.u y
  have base := OpenPhase.actual boot
  have cl : Sweeper.Clear s := by
    intro i r impossible
    exact nomatch impossible.2.2
  have paid : w.paidAll := by
    intro k m
    exact nomatch m
  have pos : PositionSearch D.sc D.u s w (fun _=>[]) :=
    ⟨Corresponds.launch T y,Bountiful.first base.base.ports rfl,fun _ m=>nomatch m⟩
  have cache : Stack.Holds D.sc D.u s w (fun _=>[]) := by
    intro k m
    exact nomatch m
  exact firstRound mkChart base cl (Cabinet.empty rfl) paid (rootsStart boot) pos cache

#print axioms firstRound
#print axioms actualLaunch
end PortChart.Exit.Reopen.Gauge
