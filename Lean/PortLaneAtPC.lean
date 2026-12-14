import PortLaneSceneBill
import PortNativePC

/-! Relocation and exact accounting of a complete scan in the
installed fixed program. The segment starts from the concrete typed
lane state and returns to the known controller PC. -/
namespace PortLaneAtPC
open Lean.Grind PortChart ParityCode ParityRectRun PortDeadlineTree
open PortDeadlineModel (HeapLayout)
open TensorBlocks (Table)
open FiveStore (Store)
open RollKernel (Recipe)
open ParityPrice (Lex)
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {s : Store F} {N w D : Nat} {l : HeapLayout d}
  {origin x : Ctrl F P} {sc : Scalars P} {p : Nat}

def scan (t : Table) := PortLaneScanRun.program t 102

theorem segment (a : Recipe .rect (2*p) (4*p+1)) (price : Cmd)
    (reject ret done : Nat) (left right gap tail : Program)
    (cfg : PortLaneScene.Config a.tab u s N w D l origin)
    (task : FiveScan.Task Nat Nat (Lex P) F)
    (es : List (Entry (Lex P) × (Nat×Nat))) (toRef : Entry (Lex P) × (Nat×Nat) → Nat×Nat)
    (ordered : es.map toRef=FiveScan.order task)
    (value : ∀ e∈es, FiveStore.eval s e.2.1 e.2.2=FiveScan.lookup task (toRef e))
    (live : PortLaneScene.State cfg es (after sc x PortLaneScanRun.initialise))
    (pc : x.pc=PortNativePC.beginAt a price left) :
    ∃ y n, ParityRectRun.Segment
      (PortController.step (PortTracked.body a price reject ret
        (PortNativePC.install a price left (scan a.tab) done right) gap tail) sc u)
      x y n ∧
      n≤(PortLaneScene.budget cfg+2)*(FiveScan.reads task+1)+4 ∧ y.pc=done ∧
      y.index 103=(if (FiveScan.run task).winner.isSome then 2 else 1) ∧
      ∀ e, (FiveScan.run task).winner=some e → y.field 1=FiveScan.lookup task e := by
  obtain ⟨z,trace,flag,result⟩ :=
    PortLaneSceneBill.run (sc:=sc) cfg task es toRef ordered value live
  obtain ⟨n,real,bill⟩ := PortNativePC.segment a price reject ret done left right gap tail trace pc
  exact ⟨jump z done,n,real,by omega,rfl,flag,result⟩

#print axioms segment
end PortLaneAtPC
