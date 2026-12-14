import BoardChronicleAudit
import BoardChronicleMass
import PortDoorPeel
namespace PortChart.Exit.Doorway
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar ParityBR ParitySenderCuts
open RebuildMove (bud tip)
open ForestLine (Touch)
open ParityNonzero BoardWalk Station
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [Std.IsLinearOrder P] [OrderedAdd P]
    {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
    {i j k l g t r e N : Nat} {L rows cols : List Nat} {h : Station sc u s w}
    {q : Tiles} {G : Graph Nat}

open TensorBlocks (Table)
open StencilRelink (Buffer)
open StencilPivotQueue (Pairs)
open FiveStore (Store eval)
open RollCode (pack)
open ParityRectRun (Segment)
open PortBill (physical)
variable {tab : Table} {D p W : Nat} {x y : Ctrl F P} {st : Store F}
local notation "Y" => (s.desk.s.entry (bud h.board.w k))

open PortEpoch.Physical.Door (Ticket Audit)

structure Counted (tab : Table) (st : Store F) (N W D p : Nat)
    (q : Tiles) (rows : List Nat) (x y : Ctrl F P) (xs : List Ticket) : Prop
    extends Peeled tab st N W D p q rows x y where
  rowBound : rows.length≤q.units.length
  operations : xs.length ≤ PeelSolve.steps rows.length
  traced : ∃ finalState, Audit (PeelImage.scope st N p (PeelSolve.limit p rows.length))
    PeelSolve.cmd (PeelImage.begin (PortChart.tape x)) finalState xs

variable {xs : List Ticket}
theorem Counted.valid (z:Counted tab st N W D p q rows x y xs) :
    ∀i∈xs,Ticket.valid N i := by
  obtain ⟨_,audit⟩:=z.traced
  exact audit.valid

theorem Counted.small [DecidableEq P] [LT P] [Std.LawfulOrderLT P] (z:Counted tab st (PortBill.physical u.n) W D p q rows x y xs)
    (legal:u.Legal) (mass:q.units.length ≤ PortController.grand u) :
    xs.length ≤ 7*PortBill.physical u.n*q.units.length+17*PortBill.physical u.n :=
  Nat.le_trans z.operations (Chronicle.squareBound legal z.rowBound mass)

theorem peelThin (front back : Program)
    (buf : Buffer tab st (PortBill.physical u.n) W D (PortChart.tape x))
    (cap : PortBill.physical u.n≤64*W*W)
    (data : PortPeelABI.Input tab (PortBill.physical u.n) D p rows cols (PortChart.tape x))
    (v : Door h k L) (a : q.Layout G) (cells : q.cells=L)
    (gate : q.g=Y) (mate : q.mate=doorRead s.desk.shelf L Y)
    (panel : Panel q s.desk.shelf rows cols) (actual : Sweeper.Match s.desk st)
    (size : s.desk.shelf.axes.length ≤ 32*u.n) (pos : 0<u.n)
    (bound : ∀ i ∈ s.desk.shelf.axes, i<PortBill.physical u.n) :
    ∃ z j, ∃ trace : List Ticket, Segment (ParityCode.code (front ++ peeler tab front.length ++ back) sc u)
      {x with pc := front.length} z j ∧
      z.pc=front.length+PeelMachine.size tab PeelSolve.cmd ∧
      j≤trace.length*PeelProbe.fee tab W ∧
      Counted tab st (PortBill.physical u.n) W D p q rows x z trace := by
  have only := clipped v a cells gate mate panel actual
  obtain ⟨slots,_⟩ := smallPeel a panel only size pos
  obtain ⟨xs,probes,found,perm,_⟩ := PortForcedMatch.exact panel.nd only
  have limit (i : Nat) (hi : i∈rows++cols) : i<PortBill.physical u.n := by
    exact bound i (List.mem_append.mpr ((List.mem_append.mp hi).imp
      (fun z => panel.row z) (fun z => panel.col z)))
  have lo:=data.low
  have hi:=data.room
  have im : PeelImage.Image tab st (PortBill.physical u.n) W D p (PeelSolve.limit p rows.length)
      (PortChart.tape x) (PortChart.tape x) (PeelImage.begin (PortChart.tape x)) :=
    PeelImage.Image.init buf (by omega) (by unfold PeelSolve.limit;omega)
  obtain ⟨state,run,len,out⟩ := PeelSolve.run data panel.nd only limit found
  obtain ⟨trace,au,limitTrace⟩:=PortEpoch.Physical.Door.extract run
  have equal : cols.length=rows.length := by
    simpa using (PortForcedMatch.begin panel.nd only).paired.length_eq
  have size' := panelSize panel a
  rw [List.length_append] at size'
  obtain ⟨z,i,e,l,o⟩ := PeelMachine.machine sc u x front back au.exact PeelSolve.checked im cap
  refine ⟨_,_,trace,e,rfl,l,⟨⟨o.live,?_,o.field,rfl,rfl,?_,?_,xs,perm,?_⟩,by omega,
    limitTrace,⟨_,au⟩⟩⟩
  · exact fun j hj m => o.fixed _ hj (by unfold PeelSolve.limit;omega)
  · exact (o.reg 6 (by decide)).trans (out.start.trans (by rw [len]))
  · exact (o.reg 7 (by decide)).trans (out.stop.trans (by rw [len]))
  · rw [←len]
    exact PeelSeal.readback out.data (fun j a b => o.data _ (by omega)
      (by unfold PeelSolve.limit;omega))

#print axioms Counted.valid
#print axioms Counted.small
#print axioms peelThin

end PortChart.Exit.Doorway
