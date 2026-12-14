import PortLaneActualConfig
import PortSeedBody

/-! Assemble the physically resident heap, endpoints and stencil using
the first-packet initializer and its real original-RAM frame. -/
namespace PortLaneActual
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open TensorBlocks (Table)
open StencilPort (header)
open PortLaneColdLaunch (Init)
open PortSeedPair (zone clone Full rowsAt restTree published series)
open PortRecordBank (Trees)
open PortScanSort (levels)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortRosterBootPC.Ready t price D x}

theorem warm (h : Init (2*D.N) prior y trees) (wide : 128≤header t) (p : Full prior trees y z)
    (card : (series prior trees y).length≤D.N*D.N) :
    PortLaneSceneStart.Warm (config h wide) (series prior trees y) z := by
  have pp := h.1.toPadded
  have ⟨protect,tape⟩ := outerFrames h p.outer wide
  have ⟨live,idx⟩ := matrix h p.outer wide
  have low : x.index 2≤clone prior := by change x.index 2≤x.index 2+512*D.N;omega
  have cap := pp.maxQueue
  have big := Nat.mul_le_mul_right (8*levels D.N) (show (PortSeedPair.queue prior).length≤2*D.N by omega)
  have enough := room h wide (Nat.le_trans p.bound (Nat.add_le_add_left big _)) _ card
  have born : clone prior≤z.index 60 := p.dock.progress
  refine ⟨⟨z.index 60,rowsAt prior trees y,restTree prior trees,published prior trees,
    ?_,?_,?_,rfl,rfl,Nat.le_trans low born,born,enough,fun r=>(pp.postTree r).2⟩,
    protect,tape,live,idx,sender h wide,p.outer.stack,?_⟩
  · exact p.book pp
  · exact p.dock.headers
  · exact pp.liveModel
  · have top : (zone prior).heap.root=(zone prior).R := by
      change (zone prior).R+(1-1)=(zone prior).R
      rfl
    exact p.heap.trans top.symm

#print axioms warm
end PortLaneActual
