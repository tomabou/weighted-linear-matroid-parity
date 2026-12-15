import WordCPUColdBody
import WordBootWiredImage

namespace WordRAM.FieldCPU.Cold
open WordRAM Ordinary Native
open WordRAM.FieldCPU.Joined (Exits)
open RollKernel (Recipe)
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000
attribute [local irreducible] WordBootComputed.program

/-- Static cold loader alignment and its final literal jump. These equations
do not unfold the ordinary ROM, program, state predicates, or seed costs. -/
theorem joinShape {k:Nat} (a:Recipe .rect (2*k) (4*k+1)) (ex:Exits)
    (resume stop ret:Nat) (tail:List Code)
    (atResume:(WordBootComputed.program a ex resume stop []).length=resume):
    let front₀:=WordBootComputed.program a ex resume stop []
    let extra := [Code.ordinary (.jump ret)]++tail
    let prog := WordBootComputed.program a ex resume stop
      (setupCode a.tab resume++(.ordinary (.jump ret))::tail)
    prog=front₀++setupCode a.tab front₀.length++extra ∧
    doneAt a.tab resume+1≤prog.length ∧
    prog.getD (doneAt a.tab resume) (.ordinary .abort)=.ordinary (.jump ret) := by
  intro front₀ extra prog
  have code0 : prog=front₀++(setupCode a.tab resume++extra) :=
    WordBootWiredImage.computed_append a ex resume stop [] (setupCode a.tab resume++extra)
  have code : prog=(front₀++setupCode a.tab resume)++extra :=
    code0.trans (List.append_assoc ..).symm
  have ln : (front₀++setupCode a.tab resume).length=doneAt a.tab resume :=
    (List.length_append ..).trans
      ((congrArg (·+(setupCode a.tab resume).length) atResume).trans (setupDone a.tab resume))
  have align : front₀++setupCode a.tab resume++extra=front₀++setupCode a.tab front₀.length++extra :=
    congrArg (fun p=>front₀++setupCode a.tab p++extra) atResume.symm
  have extraN : 1≤extra.length := Nat.succ_le_succ (Nat.zero_le tail.length)
  have bound₀ : (front₀++setupCode a.tab resume).length+1≤
       ((front₀++setupCode a.tab resume)++extra).length :=
    (Nat.add_le_add_left extraN _).trans (List.length_append ..).symm.le
  have bound : doneAt a.tab resume+1≤prog.length :=
    ((congrArg (·+1) ln).symm.le.trans bound₀).trans (congrArg List.length code).symm.le
  have jump₀ := WordBootCell.embedded (front₀++setupCode a.tab resume)
    [Code.ordinary (.jump ret)] tail 0 (Nat.zero_lt_succ 0)
  have flat : (front₀++setupCode a.tab resume)++extra=
      ((front₀++setupCode a.tab resume)++[Code.ordinary (.jump ret)])++tail :=
    (List.append_assoc ..).symm
  have jump : prog.getD (doneAt a.tab resume) (.ordinary .abort)=.ordinary (.jump ret) :=
    (congrArg (fun (x:List Code)=>x.getD (doneAt a.tab resume) (.ordinary .abort)) (code.trans flat)).trans
    ((congrArg (fun i=>(((front₀++setupCode a.tab resume)++[Code.ordinary (.jump ret)])++tail).getD i
      (.ordinary .abort)) ln.symm).trans jump₀)
  exact ⟨code.trans align,bound,jump⟩

#print axioms joinShape
end WordRAM.FieldCPU.Cold
