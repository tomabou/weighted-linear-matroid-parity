import PortWorldRun
import PortWorldPublishGap

/-! Clone/stack gap invariant for the unmodified machine. -/
namespace PortWorld
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRecordBank (Trees)

open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2500000

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}

open PortRecordBank (chosen labels ofLabels)
open PortLaunch.Records (ptr)
open PortRecordRoute (ord)
open FiveScanIndex (Tree items)
open FiveScanFast (axis)
set_option linter.unusedSectionVars false
open PortDeadlineHeap (spine head)
open PortLaneDirectory (Directory)
open PortLaneHeaders (Headers)
open PortLaneLayout (Geometry)
open FiveScanIndex (Good depth)
open PortLaneDirectory (replaceAt)
open PortLaneLayout (record)
open PortSeedThreshold (Edited source root clipped)
open PortIndexPacket (price deadline)
open ParityPrice (Lex)
open FiveScanIndex (extract)
open PortLaneAdvance (Done)
open PortScanSort (levels)

open PortScanTariff (packet)

theorem warmHeadsGap (p : Init (2*D.N) prior y trees) :
    ∃ z,Runs D.sc D.u firstHeads y z (8*D.N*packet t D.u.n) ∧ Full prior trees y z ∧
    Interior (Budget prior (queue prior).length) y z := by
  obtain ⟨z,w,h⟩ := iterate (sc:=D.sc) (u:=D.u) (body:=publish) (d:=.le 105 101)
    (n:=(queue prior).length) (k:=rowFee prior+6) (Heating prior trees y) (Heating.launch p)
    (fun _ lt _ s => ⟨by rw [test,s.1.limit,s.1.pointer];omega,Heating.publish p s lt⟩)
    (fun _ s=>by rw [test,s.1.limit,s.1.pointer];omega)
  exact ⟨z,((straight D.sc D.u y launchIndices).seq w).mono p.1.firstTariff,h⟩


#print axioms warmHeadsGap

end PortWorld
