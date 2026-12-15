import WordCPUColdPlane
import WordBootComputed



namespace WordRAM.Native.ColdPlane
open Lean.Grind WordRAM Ordinary ParityCode
set_option maxHeartbeats 1450000
set_option maxRecDepth 11000
set_option linter.unusedSectionVars false
theorem safePlace (c : StencilCode.Cmd) (p q : Nat) :
    (FieldCPU.place c p q).all instruction=true := by
  simp [FieldCPU.place,List.all_append,List.all_map,instruction]

theorem safeAssembly (p : Nat) (pieces : List FieldCPU.Piece) :
    (FieldCPU.assemble p pieces).all instruction=true := by
  induction pieces generalizing p with
  | nil=>rfl
  | cons hd tl ih =>
    obtain ⟨c,q⟩:=hd
    simp only [FieldCPU.assemble,List.all_append,safePlace,ih,Bool.and_self]


theorem safeList (xs : List Code) (ok:xs.all instruction=true) (i:Nat):
    instruction (xs.getD i (.ordinary .abort))=true:=by
  unfold List.getD
  cases h:xs[i]? with
  | none=>rfl
  | some x=>exact List.all_eq_true.mp ok x (List.mem_of_getElem? h)
theorem safePivot (p : Nat) : (WordBootPivotLayout.code p).all instruction=true:=by
  apply List.all_eq_true.mpr
  intro x h
  obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h
  apply safeList
  unfold WordBootPivotLayout.block
  dsimp only
  split
  · rfl
  split <;>rfl

theorem safeLinked : WordBootLinked.front.all instruction=true := by
  simp only [WordBootLinked.front,List.all_append,safePivot]
  rfl
open WordAudit.Foreign.Weave (Plot emit)
theorem safeEmit (a:Plot) (pc:Nat) : (emit a pc).all instruction=true:=by
  induction a generalizing pc <;>simp only [emit,List.all_append,List.all_cons,List.all_nil,instruction, *, Bool.and_self]
#print axioms safeLinked
end WordRAM.Native.ColdPlane


namespace WordRAM.Native.ColdPlane
open Lean.Grind WordRAM Ordinary ParityCode FieldCPU FieldCPU.Portal.Loop RollKernel 

open WordAudit.Foreign.Weave (beginAt driveAt stagedAt atGate hub)
theorem safeCore (T:TensorBlocks.Table) (p:Nat) : (Gauss.core T p).all instruction=true:=by
  simp [Gauss.core,List.all_map,instruction]
theorem safeAttach (p:Nat) : (WordBootBasis.attach p).all instruction=true:=by rfl
theorem safeWarm (p:Nat) : (Low32.Salary.Opening.warm p).all instruction=true:=by rfl
theorem safeSlot : instruction WordBootRosterAt.slot=true:=by rfl
theorem safeBegin (T:TensorBlocks.Table) (p r:Nat) : (beginAt T p r).all instruction=true:=by
  simp only [beginAt,List.all_append,safeEmit]
  rfl
theorem safeDrive (T:TensorBlocks.Table) (p r:Nat) : (driveAt T p r).all instruction=true:=by
  simp only [driveAt,stagedAt,atGate,hub,List.all_append,safeEmit]
  rfl
theorem safeRoster (p e:Nat) : (roster p e).all instruction=true:=by rfl
theorem safeControl (p:Nat) (ex:Joined.Exits) : (control p ex).all instruction=true:=by rfl
end WordRAM.Native.ColdPlane



namespace WordRAM.Native.ColdPlane
open Lean.Grind WordRAM Ordinary ParityCode FieldCPU FieldCPU.Portal.Loop RollKernel 
theorem safePrelude (T : TensorBlocks.Table) :
    (WordBootComputed.prelude T).all instruction=true := by
  unfold WordBootComputed.prelude WordBootArranged.prelude WordBootArranged.base WordBootSealRoster.code
  rw [WordBootSealLink.exact_link]
  unfold FieldCPU.link WordBootFullWarm.code WordBootWithPrices.program
  rw [←FieldCPU.Gauss.tail]
  unfold WordBootWithPrices.frontWith FieldCPU.Gauss.suffix
  simp only [List.all_append,safePlace,safeLinked,WordBootPrimeAt.text,safeEmit,List.all_cons,safeCore,safeAttach,safeWarm,safeSlot]
  rfl

theorem safeBoot {k:Nat} (a:Recipe .rect (2*k) (4*k+1)) (ex:FieldCPU.Joined.Exits) (resume stop:Nat) :
    (WordBootComputed.program a ex resume stop []).all instruction=true := by
  unfold WordBootComputed.program computed fullProgram stationed program executable library anchor signals board writers
  simp only [List.all_append,safePrelude,safeAssembly,safeBegin,safeDrive,safeRoster,safeControl]
  rfl

#print axioms safeBoot
#print axioms run_append
end WordRAM.Native.ColdPlane
