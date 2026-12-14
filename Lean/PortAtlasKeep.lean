import PortAtlasStart

/-! The entire populated seed image is invariant under register-only preparation. -/
namespace PortAtlas
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortRecordBank (Trees)
open PortLaunch.Records (base)

open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2500000

variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}

set_option linter.unusedSectionVars false in
theorem Seeded.next (h : Seeded prior y trees) (wide : 128≤header t)
    (keep : ∀ i,i<58 ∨ 97≤i → z.index i=y.index i)
    (val : z.value=y.value) (field : z.field=y.field) (res : z.result=y.result) :
    Seeded prior z trees :=
  ⟨preserve h.toReady wide ⟨fun i a _=>keep i a,val,field,res⟩,
    h.board.next (ready h.toReady).low (fun _ a=>keep _ (by omega))⟩

#print axioms Seeded.next

end PortAtlas

