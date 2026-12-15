import WordCPUQuietDry
import WordCPUZoneMove
import WordReleaseStaticDry
import WordGaugeGridRearm
import WordCPUProvider

namespace WordAudit.Clock.Agenda.Send.High.Grid
open WordRAM Native Ordinary FieldCPU
open WordRAM.Native.Flow (Dry Good byScan)
open RollKernel (Recipe)
open Repair.Reseat
open WordAudit.Sweep
set_option maxRecDepth 14500
set_option maxHeartbeats 3300000

/-- Location independence: a candidate marked section could in principle occur
at other addresses. Its settlement starts with a MOV absent from both closed
output regions. No uniqueness of linkage or relative-PC assumption is needed. -/
theorem stationedMove {k b d:Nat} (a:Recipe .rect (2*k) (4*k+1))
    (marked:Nat→Nat→List Code)
    (shape:∀p pc,(marked p pc).length=(marked p 0).length)
    (body:∀p pc,Dry (marked p pc))
    (back:Dry (stationed a (loadedSeed a (wordDesign d)) marked).back)
    (word:Small b (binary a (stationed a (loadedSeed a (wordDesign d)) marked)).length) :
    let g:=wordDesign d
    let c:=stationed a (loadedSeed a g) marked
    ∃zone:Nat→Prop,Good b zone 0 (binary a c) ∧
      ∀p pc,At p (Lapse.settle a p pc) (binary a c) → ¬zone p := by
  intro g c
  let s:=loadedSeed a g
  have fixed := fixedBranch a s shape
  obtain ⟨t,eq⟩:=installedStart a s (Seed.sectionAt a.tab) (Bind.mountedAt a.tab) (quietPost marked) fixed
  have low : coldPC a g≤(binary a c).length := by
    change binary a c=WordBootComputed.program a s.ex (coldPC a s) s.halt []++s.init++
      (Code.ordinary (.jump (loopHead a c))::t) at eq
    have l : coldPC a g=(WordBootComputed.program a s.ex (coldPC a s) s.halt []).length :=
      (coldPC_eq a s _).symm
    rw [l,eq,List.length_append,List.length_append]
    exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have bits : Small b 478 := word.down ((Nat.le_of_lt (coldFloor a g)).trans low)
  have init : Dry s.init := Native.Flow.Dry.coldSetup a.tab (coldPC a g)
  have mid : Dry c.middle := Native.Flow.Dry.mountedCalendar a.tab (meterPc a s (Seed.sectionAt a.tab))
  have rest : Dry c.rest := Native.Flow.nilDry
  have extra : Dry c.extra := Native.Flow.nilDry
  have boot:∃t, binary a c=WordBootLinked.front++t := by
    obtain ⟨mid,stage,_⟩:=Native.Flow.Ext.cold a s.ex (coldPC a s) s.halt
    change WordBootComputed.program a s.ex (coldPC a s) s.halt []=WordBootLinked.front++mid at stage
    change binary a c=WordBootComputed.program a s.ex (coldPC a s) s.halt []++s.init++
      (Code.ordinary (.jump (loopHead a c))::t) at eq
    refine ⟨mid++s.init++(Code.ordinary (.jump (loopHead a c))::t),?_⟩
    simp only [eq,stage,List.append_assoc]
  exact moveZone a c word bits (dryStationInit a s marked init) mid
    (dryStationThrough a s marked body) (Native.Flow.Ext.grid a c rest extra back) boot


private theorem specializeMove {k b p pc:Nat} (a:Recipe .rect (2*k) (4*k+1)) (prog:List Code)
    (all:∃zone:Nat→Prop,Good b zone 0 prog ∧
      ∀p pc,At p (Lapse.settle a p pc) prog → ¬zone p)
    (loc:At p (Lapse.settle a p pc) prog) : ∃zone:Nat→Prop,Good b zone 0 prog ∧ ¬zone p := by
  obtain ⟨zone,G,V⟩:=all
  exact ⟨zone,G,V p pc loc⟩

theorem bareStationMove {k b d:Nat} (a:Recipe .rect (2*k) (4*k+1))
    (marked:Nat→Nat→List Code)
    (shape:∀p pc,(marked p pc).length=(marked p 0).length)
    (body:∀p pc,Dry (marked p pc))
    (word:Small b (binary a (stationed a (loadedSeed a (wordDesign d)) marked)).length)
    {p pc:Nat}
    (loc:At p (Lapse.settle a p pc) (binary a (stationed a (loadedSeed a (wordDesign d)) marked))) :
    let c:=stationed a (loadedSeed a (wordDesign d)) marked
    ∃zone:Nat→Prop, Good b zone 0 (binary a c) ∧ ¬zone p := by
  let s:=loadedSeed a (wordDesign d)
  let p:=prepared a s (Seed.sectionAt a.tab) (Bind.mountedAt a.tab) (quietPost marked)
  have out : Dry (stationed a s marked).back := by
    change Dry ([]++afterCode a p)
    exact Native.Flow.nilDry.cat (Native.Flow.Dry.afterCode a p)
  exact specializeMove a (binary a (stationed a s marked)) (stationedMove a marked shape body out word) loc

#print axioms stationedMove
#print axioms bareStationMove
end WordAudit.Clock.Agenda.Send.High.Grid
