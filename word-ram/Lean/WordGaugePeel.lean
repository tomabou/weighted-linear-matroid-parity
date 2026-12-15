import WordGaugeRemap
import WordGaugeMating
namespace PortChart.Exit.Doorway.Resident
open Lean.Grind ParityCode ParityPrice ParityGuard ParityBridge ParityBud
  ParitySenderTrack ParitySenderPair ParitySenderClose ParityLayout
  ForestLine.Executable PortPivot ParityConnectGate ParityPeelPass
  RebuildGeometry RebuildLive RebuildRetire RebuildBorder RebuildGraftDual
  RebuildMachine BoardCalendar ParityBR ParitySenderCuts
open RebuildMove (bud tip)
open ForestLine (Touch)
open ParityNonzero BoardWalk Station
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2700000
set_option maxRecDepth 7000
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [Std.IsLinearOrder P] [OrderedAdd P]
    {sc : Scalars P} {u : Input F P} {s : Frontline F P} {w : Books P}
    {i j k l g t r e N : Nat} {L rows cols : List Nat} {h : Station sc u s w}
    {q : Tiles} {G : Graph Nat}

variable {S : FiveStore.Store F} {top : Nat} {name : Nat→Nat}

open WordRAM WordRAM.FieldCPU WordRAM.Ordinary WordRAM.Native
open RollCode (Tape pack)
open TensorBlocks (Table)
open StencilRelink (Buffer)
open StencilPivotQueue (Pairs)
open PortBill (physical)
variable {tab : TensorBlocks.Table} {D p W b f n : Nat} {ctrl : Ctrl F P} {X Y : Tape F}

def quotation (tab : TensorBlocks.Table) (N W d : Nat) :=
  400*N*(d+1)*PeelProbe.fee tab W

structure Peeled (tab : TensorBlocks.Table) (S : FiveStore.Store F) (N W D p : Nat)
    (name : Nat→Nat) (q : Tiles) (rows : List Nat) (X Y : Tape F) : Prop where
  buffer : Buffer tab S N W D Y
  fixed : ∀ j, StencilPort.header tab≤j → j<p ∨ p+2*N≤j → Y.ix j=X.ix j
  field : ∀ j, 3≤j → Y.mem j=X.mem j
  start : Y.ix 28=p+3*rows.length
  stop : Y.ix 29=p+5*rows.length
  pairs : ∃ xs : Pairs, xs.Perm (rows.map (fun i => (name i,name (q.mate i)))) ∧
    StencilPivotQueue.words Y (p+3*rows.length) xs

theorem smallPeel (a : q.Layout G) (b : Panel q s.desk.shelf rows cols)
    (tight : Only s.desk.shelf.M rows cols q.mate)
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


theorem native (C : Codec F f) (H : WordRAM.Native.File b) (weights : Ix b→WordRAM.Word b)
    (front back : List Code) (ret : Nat)
    (buf : Buffer tab S (PortBill.physical u.n) W D X)
    (cap : PortBill.physical u.n≤64*W*W)
    (data : PortPeelABI.Input tab (PortBill.physical u.n) D p (rows.map name) (cols.map name) X)
    (v : Door h k L) (a : q.Layout G) (cells : q.cells=L)
    (gate : q.g=s.desk.s.entry (bud h.board.w k)) (mate : q.mate=doorRead s.desk.shelf L q.g)
    (panel : Panel q s.desk.shelf rows cols) (actual : WordField.Model s name top S)
    (size : s.desk.shelf.axes.length ≤ 32*u.n) (pos : 0<u.n)
    (ceil : top≤PortBill.physical u.n)
    (pre : FieldCPU.Start (Mating.link front tab ret back) u (pack ctrl X front.length) n)
    (space : Small b (n+quotation tab (PortBill.physical u.n) W q.units.length)) :
    ∃ Y j, j≤quotation tab (PortBill.physical u.n) W q.units.length ∧
      FieldCPU.Start (Mating.link front tab ret back) u
        (pack ctrl Y (front.length+PeelMachine.size tab PeelSolve.cmd)) (n+j) ∧
      Native.Run C ⟨image b C u,weights⟩ (Mating.link front tab ret back)
        (FieldCPU.state C H (pack ctrl X front.length))
        (.step (FieldCPU.state C H (pack ctrl Y ret))) (j+1) ∧
      Peeled tab S (PortBill.physical u.n) W D p name q rows X Y := by
  rw [gate] at mate
  have o:=clipped v a cells gate mate panel
  obtain ⟨slots,small⟩:=smallPeel (u:=u) a panel o size pos
  have rl (i : Nat) (mi : i∈rows) : WordField.live s i:=List.mem_append.mpr (.inl (panel.row mi))
  have cl (j : Nat) (mj : j∈cols) : WordField.live s j:=List.mem_append.mpr (.inr (panel.col mj))
  have only:=remap actual rl cl o
  have nd:=distinct actual.toIndexed panel.nd rl cl
  obtain ⟨xs,probes,found,perm,_⟩:=PortForcedMatch.exact nd only
  have limit (i : Nat) (hi : i∈rows.map name++cols.map name) : i<PortBill.physical u.n:=by
    rw [←List.map_append] at hi
    obtain ⟨j,mj,rfl⟩:=List.mem_map.mp hi
    exact Nat.lt_of_lt_of_le (actual.lt _ ((List.mem_append.mp mj).elim (rl j) (cl j))) ceil
  have lo:=data.low
  have hi:=data.room
  have im : PeelImage.Image tab S (PortBill.physical u.n) W D p (PeelSolve.limit p (rows.map name).length)
      X X (PeelImage.begin X) :=
    PeelImage.Image.init buf (by omega) (by unfold PeelSolve.limit;rw [List.length_map];omega)
  obtain ⟨st,run,len,out⟩:=PeelSolve.run data nd only limit found
  obtain ⟨z,i,e,l,res⟩:=PeelMachine.machine sc u ctrl (erase front) (.jump ret::erase back)
    run PeelSolve.checked im cap
  rw [List.length_map] at l len res
  have bound : i≤quotation tab (PortBill.physical u.n) W q.units.length :=
    Nat.le_trans l (Nat.mul_le_mul_right _ small)
  obtain ⟨start,exec⟩:=Mating.run C H weights front back ret e pre (space.down (Nat.add_le_add_left bound n))
  refine ⟨_,_,bound,start,exec,res.live,?_,res.field,?_,?_,xs,?_,?_⟩
  · exact fun j hj m => res.fixed _ hj (by unfold PeelSolve.limit;omega)
  · exact (res.reg 6 (by decide)).trans (out.start.trans (by rw [len]))
  · exact (res.reg 7 (by decide)).trans (out.stop.trans (by rw [len]))
  · rw [List.map_map] at perm
    refine perm.trans (List.Perm.of_eq (List.map_congr_left ?_))
    intro i mi
    simp only [Function.comp_apply,forward q.mate actual.toIndexed (rl i mi)]
  · rw [←len]
    exact PeelSeal.readback out.data (fun j a b => res.data _ (by omega)
      (by unfold PeelSolve.limit;omega))

#print axioms native
end PortChart.Exit.Doorway.Resident
