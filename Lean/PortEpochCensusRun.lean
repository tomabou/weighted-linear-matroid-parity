import PortEpochCensusCost
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortEpoch.Census
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortChart.Replay (Untouched hop hopRun jumped)
open PortGauge.Reroll (Quiet loReg hiReg control)
open PortGauge.Form (Raw)
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ParityDefect (defect single)
open PortController (grand span)
open PortChart.Exit (graph Harvest rack)
open PortGauge.Trim (Region)
open ParityPriceDigits (count)
set_option maxHeartbeats 2500000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {X N i j k l H G : Nat}
    {rs : List Nat} {u : Input F P}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}


open PortGauge.Trim (Closed)
open PortGauge.Trim.Yard (allocate)
open PortGauge.Trim.Yard.Ink (Carry)
open PortGauge.Trim.Pack (rawJoin)
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {h : Harvest F P} {d : PortPivot.Bid} {p : Region} {routes : Nat → List Nat}
  {s : FiveStore.Store F} {R : Nat}

theorem inspect (legal : u.Legal) (a : h.Contact sc u)
    (c : Closed t u d h p routes x s) :
    ∃y j,Runs sc u (census t) x y j ∧ Flat x y ∧
      (test y (.le 10 12) ↔ defect h.board.B' (graph u)=0) ∧
      j+2≤130*(physical u.n*physical u.n) := by
  have floor:=PortGauge.Reroll.controlFloor t u.n
  have order:=c.last.place.order
  have hi:=StencilPivotWindow.ceiling t
  have lo : 49≤p.X:=by omega
  have both : Raw x p.X ((rack h.board).rows++(rack h.board).cols):=c.last.raw
  have raw := (rawJoin.mp both).1
  have key:=c.last.ctrl.labels
  have last:=c.last.ctrl.colLabels.trans c.last.place.split
  have dim : x.index (header t)=physical u.n:=c.scene.live.live.dim
  obtain ⟨w,b,f,r⟩:=startRun sc u c.banks.manifest dim raw lo key last
  obtain ⟨y,k,g,z⟩:=scanRun sc u r lo (by omega) (cap u a.phase.even legal)
  have count:=c.few
  have ml:=legal.2.1
  have small:(rack h.board).rows.length≤physical u.n:=by
    rw [(PortGauge.Trim.Yard.digits a a.phase.even).1]
    unfold physical at count ⊢
    omega
  exact ⟨y,_,b.seq k,thenFlat f g,z.trans (correct a),price u a.phase.even legal small⟩

theorem keepDual (legal : u.Legal) (m : PortShadow.Dual t u d h p routes x s)
    (f : Flat x y) : PortShadow.Dual t u d h p routes y s := by
  have no : PortShadow.Only x y 0 (physical u.n):=
    ⟨f.same,fun _ _=>congrFun f.val _,f.field,f.res⟩
  have pad:=m.closed.last.place.order
  refine ⟨PortShadow.closedBefore no legal m.closed (by omega),
    m.layer.before m.closed.last no (by omega),?_,?_⟩
  · intro i mi
    rw [PortDeadlineMerge.key,f.val]
    exact m.signed _ mi
  intro i mi
  rw [PortDeadlineMerge.key,f.val]
  exact m.active _ mi

theorem keepCarry (pr : h.Restart sc u routes)
    (a : PortGauge.Trim.Yard.Ink.Carry t u h R routes x) (f : Flat x y) : PortGauge.Trim.Yard.Ink.Carry t u h R routes y := by
  have low:=PortGauge.Reroll.controlFloor t u.n
  have start:=a.region.low
  have high:=a.region.place.order
  have ref:=PortFreshBank.before t u
  have top:49≤PortFreshBank.top t u:=by unfold PortFreshBank.top;omega
  have v:R≤PortGauge.Trim.Yard.vault u.n R:=Nat.le_add_right _ _
  have ds:49≤PortSeat.depot u.n R:=by unfold PortSeat.depot;omega
  have tb:49≤PortSeat.table u.n R:=by unfold PortSeat.table;omega
  have hh:49≤PortSeat.handle u.n R:=by unfold PortSeat.handle;omega
  refine ⟨a.region,⟨a.arena.above,?_,?_,?_⟩,(f.same _ (by omega)).trans a.pin,
    a.log.keep (fun _ l _=>f.same _ (by omega)),?_,?_,a.bound⟩
  · rw [f.same _ (by omega)]
    exact a.arena.safe
  · exact (f.same _ (by omega)).trans a.arena.first
  · exact (f.same _ (by omega)).trans a.arena.last
  · exact a.hooks.move (fun k m=>a.bound _ (PortSeat.rawDonor pr k m))
      (fun _ l _=>f.same _ (by omega)) (fun _ l _=>f.same _ (by omega))
  exact a.locate.transport (fun _ l _=>f.same _ (by omega))

#print axioms inspect
#print axioms keepDual
#print axioms keepCarry
end PortEpoch.Census

