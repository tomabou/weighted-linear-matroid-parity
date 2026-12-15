import WordAuditSweepSetup
import WordAuditSweepSource
namespace WordAudit.Sweep.Seed
open Lean.Grind ParityCode ParityMachine ParityRectRun
open WordRAM WordRAM.Native WordRAM.Native.Low32 WordRAM.Ordinary
open RollCode (Tape pack setI)
open WordRAM.FieldCPU (state Start env)
open StencilRelink (Buffer Frame)
open StencilPort (header)
open StencilCode (Atom Runs straight after act iterate)
set_option maxHeartbeats 1400000
set_option maxRecDepth 7300
set_option linter.unusedSectionVars false
variable {F P:Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f N D B n pc r i j k:Nat} {X Y:Tape F} {ctrl:Ctrl F P} {H J:File b}
  {C:Codec F f} {I:InputROM b f} {prog:List Native.Code}
  {tab:TensorBlocks.Table} {S:FiveStore.Store F} {w:Nat} {u:Input F P} {sc:Scalars P}

open WordRAM.FieldCPU.Arena (pinned preserve)
open WordRAM.FieldCPU.Trie (Full spare outside)
variable {stop:Nat} {weights:Ix b→Word b}

open WordRAM.FieldCPU.DonorScan.Deck (Site)
open StencilCode (size)
def nextPc (tab:TensorBlocks.Table) (pc:Nat):=pc+(size (launch tab)+1)
def engine (tab:TensorBlocks.Table) (pc stop:Nat):List Native.Code:=
  FieldCPU.place (launch tab) pc (nextPc tab pc)++regs++
    source tab (nextPc tab pc+3) stop

structure Layout (b:Nat) (tab:TensorBlocks.Table) (pc stop:Nat) (prog:List Native.Code):Prop where
  link:FieldCPU.Site prog (launch tab) pc (nextPc tab pc)
  reg:Site prog b (nextPc tab pc) regs
  plan:Image b tab (nextPc tab pc+3) stop prog

theorem layout (tab:TensorBlocks.Table) (front back:List Native.Code)
    (room:Small b (nextPc tab front.length+91)):
    Layout b tab front.length stop (front++engine tab front.length stop++back):=by
  let head:=front++FieldCPU.place (launch tab) front.length (nextPc tab front.length)
  have n:head.length=nextPc tab front.length:=by
    simp only [head,List.length_append,FieldCPU.place,List.length_map,StencilCode.length,
      List.length_singleton,nextPc]
  have n':(head++regs).length=nextPc tab front.length+3:=by rw [List.length_append,n];rfl
  constructor
  · refine ⟨front,regs++source tab (nextPc tab front.length+3) stop++back,?_,rfl⟩
    simp only [engine,FieldCPU.link,List.append_assoc]
  · have v:Site (head++regs++source tab (nextPc tab front.length+3) stop++back) b head.length regs:=by
      refine ⟨?_,?_⟩
      · rw [n]
        exact room.down (show nextPc tab front.length+3≤nextPc tab front.length+91 by omega)
      intro i lt
      simp only [List.append_assoc,List.getD,List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left,List.getElem?_append_left lt]
    rw [n] at v
    simpa only [engine,head,List.append_assoc] using v
  have src:=assembled (stop:=stop) (b:=b) tab (head++regs) back (by rw [n'];exact room)
  rw [n'] at src
  simpa only [engine,head,List.append_assoc] using src

#print axioms layout
end WordAudit.Sweep.Seed
