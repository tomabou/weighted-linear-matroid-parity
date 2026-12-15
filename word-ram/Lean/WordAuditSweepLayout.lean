import WordAuditSweepGather
import WordAuditSweepJump
import WordAuditSweepFire
namespace WordAudit.Sweep
open Lean.Grind ParityCode ParityMachine ParityRectRun
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open Chrono.Tint (Reads load)
open RollCode (Tape pack setI)
open Probe (index Lines)
open WordRAM.FieldCPU (state)
open WordRAM.FieldCPU.DonorScan.Deck (Site)
open Flat.Trie (Tree Fixed convert route costAt)
open WordAudit.Schur (patch)
open WordBootCursor (write write_read)
open WordBootGate (save)
set_option maxHeartbeats 1200000
set_option maxRecDepth 7100
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f N D B n pc r i j k:Nat} {X Y:Tape F} {ctrl:Ctrl F P} {H J:File b} {e:Expr}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}
  {σ τ:State b f}
open PortChart.Exit.Sweeper (Cue)
open StencilRelink (Buffer Frame)
open FieldCPU (Start env)
open StencilShearOne (fee cmd)
variable {S T:FiveStore.Store F} {tab:TensorBlocks.Table} {q:Cue}
  {w ret:Nat} {u:Input F P} {sc:Scalars P} {weights:Ix b→Word b}
open WordAudit.Pairs.Build (at8)
variable {stop:Nat}

def count:=at8 31 .zero
def remaining:Expr:=.add count (.mul (.reg .scale) (.reg .ti))
def sideAt:=at8 14 axis
def call (tab:TensorBlocks.Table) (pc:Nat) (col:Bool):=
  if col then pc+64 else pc+64+(StencilCode.size (cmd tab true)+1)
def head (pc stop:Nat):List Native.Code:=
  [.compute false .ti .zero,.branch remaining .zero stop,.branch (select axis) .zero (pc+62)]
def tail (tab:TensorBlocks.Table) (pc:Nat):List Native.Code:=
  [.branch sideAt .zero (call tab pc false),.branch .zero .zero (call tab pc true),
    .compute false .ti (Ingest.inc .ti),.branch .zero .zero (pc+1)]
def core (tab:TensorBlocks.Table) (pc stop:Nat):List Native.Code:=
  head pc stop ++ gather (pc+3) ++ tail tab pc
def block (tab:TensorBlocks.Table) (pc stop:Nat):List Native.Code:=
  core tab pc stop ++ FieldCPU.place (cmd tab true) (call tab pc true) (pc+62) ++
    FieldCPU.place (cmd tab false) (call tab pc false) (pc+62)

structure Layout (b:Nat) (tab:TensorBlocks.Table) (pc stop:Nat) (prog:List Native.Code):Prop where
  unit:Site prog b pc (core tab pc stop)
  invoke:∀c,FieldCPU.Site prog (cmd tab c) (call tab pc c) (pc+62)

theorem build (tab:TensorBlocks.Table) (front back:List Native.Code)
    (bound:Small b (front.length+64)):
    Layout b tab front.length stop (front++block tab front.length stop++back):=by
  let p:=front.length
  let runner:=front++core tab p stop
  let col:=FieldCPU.place (cmd tab true) (call tab p true) (p+62)
  let row:=FieldCPU.place (cmd tab false) (call tab p false) (p+62)
  have a:runner.length=call tab p true:=by
    unfold runner
    rw [List.length_append];rfl
  have d:(runner++col).length=call tab p false:=by
    rw [List.length_append,a]
    unfold col FieldCPU.place
    simp only [List.length_append,List.length_map,StencilCode.length,List.length_singleton]
    rfl
  constructor
  · refine ⟨bound,?_⟩
    intro i hi
    simp only [block,List.append_assoc,List.getD,List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left,List.getElem?_append_left hi]
  intro c
  cases c
  · refine ⟨runner++col,back,?_,d.symm⟩
    rw [FieldCPU.link,d]
    simp only [block,runner,col,p,List.append_assoc]
  refine ⟨runner,row++back,?_,a.symm⟩
  rw [FieldCPU.link,a]
  simp only [block,runner,row,p,List.append_assoc]

theorem Layout.fit (a:Layout b tab pc stop prog):Small b (pc+64):=a.unit.cap

theorem Layout.gatherAt (a:Layout b tab pc stop prog):
    Site prog b (pc+3) (gather (pc+3)):=a.unit.left.right

#print axioms build
end WordAudit.Sweep
