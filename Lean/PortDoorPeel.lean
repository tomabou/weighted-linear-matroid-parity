import PortDoorSquare
import PortPeelLead
import PortChartRelease
/-! A physical peel restricted to the visible contact rectangle. This
is the existing machine code, omitting only the pivot-queue seal (which
would overwrite live parent metadata). All reads probe the actual store. -/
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

def peeler (tab : Table) := PeelMachine.emit tab PeelSolve.cmd

def quotation (tab : Table) (N W d : Nat) :=
  400*N*(d+1)*PeelProbe.fee tab W

structure Peeled (tab : Table) (st : Store F) (N W D p : Nat)
    (q : Tiles) (rows : List Nat) (x y : Ctrl F P) : Prop where
  buffer : Buffer tab st N W D (PortChart.tape y)
  fixed : ∀ j, StencilPort.header tab≤j → j<p ∨ p+2*N≤j → y.index j=x.index j
  field : ∀ j, 3≤j → y.field j=x.field j
  value : y.value=x.value
  result : y.result=x.result
  start : y.index 28=p+3*rows.length
  stop : y.index 29=p+5*rows.length
  pairs : ∃ xs : Pairs, xs.Perm (rows.map (fun i => (i,q.mate i))) ∧
    StencilPivotQueue.words (PortChart.tape y) (p+3*rows.length) xs

theorem smallPeel (a : q.Layout G) (b : Panel q s.desk.shelf rows cols)
    (tight : Only (eval st) rows cols q.mate)
    (size : s.desk.shelf.axes.length ≤ 32*u.n) (pos : 0<u.n) :
    5*rows.length+1 ≤ 2*PortBill.physical u.n ∧
    PeelSolve.steps rows.length ≤ 400*PortBill.physical u.n*(q.units.length+1) := by
  have equal : cols.length=rows.length := by
    simpa using! (PortForcedMatch.begin b.nd tight).paired.length_eq
  have sub : rows++cols ⊆ s.desk.shelf.axes := by
    intro i hi
    exact List.mem_append.mpr ((List.mem_append.mp hi).imp (fun z => b.row z) (fun z => b.col z))
  have lim := ParityForecast.distinct_cost b.nd sub
  have vis := panelSize b a
  rw [List.length_append] at lim vis
  have le : rows.length+1≤PortBill.physical u.n := by unfold PortBill.physical;omega
  refine ⟨by unfold PortBill.physical;omega,?_⟩
  have qt := Nat.mul_le_mul le (show rows.length+1 ≤ 2*(q.units.length+1) by omega)
  unfold PeelSolve.steps
  rw [Nat.pow_two,Nat.mul_assoc]
  rw [Nat.mul_left_comm (PortBill.physical u.n) 2] at qt
  omega

theorem peel (front back : Program)
    (buf : Buffer tab st (PortBill.physical u.n) W D (PortChart.tape x))
    (cap : PortBill.physical u.n≤64*W*W)
    (data : PortPeelABI.Input tab (PortBill.physical u.n) D p rows cols (PortChart.tape x))
    (v : Door h k L) (a : q.Layout G) (cells : q.cells=L)
    (gate : q.g=Y) (mate : q.mate=doorRead s.desk.shelf L Y)
    (panel : Panel q s.desk.shelf rows cols) (actual : Sweeper.Match s.desk st)
    (size : s.desk.shelf.axes.length ≤ 32*u.n) (pos : 0<u.n)
    (bound : ∀ i ∈ s.desk.shelf.axes, i<PortBill.physical u.n) :
    ∃ z j, Segment (ParityCode.code (front ++ peeler tab front.length ++ back) sc u)
      {x with pc := front.length} z j ∧
      z.pc=front.length+PeelMachine.size tab PeelSolve.cmd ∧
      j≤quotation tab (PortBill.physical u.n) W q.units.length ∧
      Peeled tab st (PortBill.physical u.n) W D p q rows x z := by
  have only := clipped v a cells gate mate panel actual
  obtain ⟨slots,small⟩ := smallPeel a panel only size pos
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
  obtain ⟨z,i,e,l,o⟩ := PeelMachine.machine sc u x front back run PeelSolve.checked im cap
  refine ⟨_,_,e,rfl,Nat.le_trans l (Nat.mul_le_mul_right _ small),
    o.live,?_,o.field,rfl,rfl,?_,?_,xs,perm,?_⟩
  · exact fun j hj m => o.fixed _ hj (by unfold PeelSolve.limit;omega)
  · exact (o.reg 6 (by decide)).trans (out.start.trans (by rw [len]))
  · exact (o.reg 7 (by decide)).trans (out.stop.trans (by rw [len]))
  · rw [←len]
    exact PeelSeal.readback out.data (fun j a b => o.data _ (by omega)
      (by unfold PeelSolve.limit;omega))

#print axioms smallPeel
#print axioms peel

end PortChart.Exit.Doorway
