import PortLaneScene
import PortLaneProjection

/-! The complete paid scan is exactly the reference FiveScan run from
a physically resident stable lane scene. It charges only observed
misses, the optional winner, and the constant empty sentinel. -/
namespace PortLaneSceneBill
open Lean.Grind PortChart ParityCode PortDeadlineTree
open PortDeadlineModel (HeapLayout)
open ParityPrice (Lex)
open TensorBlocks (Table)
open FiveStore (Store)
open FiveScan (Task lookup inspect)
open PortLaneScanRun (Answer)
set_option linter.unusedSectionVars false
set_option linter.listVariables false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {tab : Table} {u : Input F P} {s : Store F} {N w D : Nat}
  {l : HeapLayout d} {origin x : Ctrl F P} {sc : Scalars P}

theorem run (a : PortLaneScene.Config tab u s N w D l origin)
    (task : Task Nat Nat (Lex P) F)
    (es : List (Entry (Lex P) × (Nat×Nat)))
    (toRef : Entry (Lex P) × (Nat×Nat) → Nat×Nat)
    (ord : es.map toRef=FiveScan.order task)
    (val : ∀ e∈es, FiveStore.eval s e.2.1 e.2.2=lookup task (toRef e))
    (live : PortLaneScene.State a es (after sc x PortLaneScanRun.initialise)) :
    ∃ y, Runs sc u (PortLaneScanRun.program tab 102) x y
      ((PortLaneScene.budget a+2)*(FiveScan.reads task+1)+3) ∧
      y.index 103=(if (FiveScan.run task).winner.isSome then 2 else 1) ∧
      ∀ e, (FiveScan.run task).winner=some e → y.field 1=lookup task e := by
  let base := fun i : Entry (Lex P) × (Nat×Nat) => FiveStore.eval s i.2.1 i.2.2
  have z := PortLaneProjection.sameValue toRef (lookup task) base es val
  rw [ord] at z
  have z' := PortLaneScanBill.either (a:=task) (FiveScan.order task)
  rw [←(FiveScan.verified task).1] at z'
  have known := z'.1
  rw [z.1] at known
  obtain ⟨y,trace,flag,found⟩ := PortLaneScene.run (sc:=sc) a live
  have goal : PortLaneScanRun.Answer.visits base es≤FiveScan.reads task+1 := by
    rw [←z.2,z'.2]
    unfold FiveScan.reads
    omega
  have paid := Nat.add_le_add_right (Nat.mul_le_mul_left (PortLaneScene.budget a+2) goal) 3
  change y.index 103=(Answer.find base es).flag at flag
  refine ⟨y,trace.mono paid,?_,?_⟩
  · cases e : Answer.find base es with
    | none =>
      rw [e] at known flag
      have absent : (FiveScan.run task).winner=none := known.symm
      simpa [absent,Answer.flag] using flag
    | hit i =>
      rw [e] at known flag
      have present : (FiveScan.run task).winner=some (toRef i) := known.symm
      simpa [present,Answer.flag] using flag
  · intro k h
    rw [h] at known
    cases e : Answer.find base es with
    | none => simp [e,PortLaneProjection.Answer.map,PortLaneScanBill.toOption] at known
    | hit i =>
      have label : toRef i=k := by simpa [e,PortLaneProjection.Answer.map,PortLaneScanBill.toOption] using known
      have mem : i∈es := by
        clear h known label trace paid goal z z' val flag found ord live
        induction es with
        | nil => simp [Answer.find] at e
        | cons p ps ih =>
          by_cases absent : base p=0
          · have e' : Answer.find base ps=.hit i := by simpa [Answer.find,absent] using e
            exact List.mem_cons_of_mem p (ih e')
          · have eq : p=i := by simpa [Answer.find,absent] using e
            exact List.mem_cons.mpr (.inl eq.symm)
      have v : base i=lookup task k := by rw [←label]; exact val i mem
      exact (found i e).trans v

#print axioms run
end PortLaneSceneBill
