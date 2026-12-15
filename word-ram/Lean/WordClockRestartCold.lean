import WordClockRestartGrid
import WordGaugeDirectPosition
namespace WordAudit.Clock.Agenda.Send.High.Grid
open WordRAM WordRAM.Native WordRAM.FieldCPU
open WordBootWiredImage (clockStart computed_append contactStart meeting)
open WordRAM.FieldCPU.Repair.Reseat (At recovery)
open WordRAM.Native.Low32.Salary.Roster.Journal.Meter
open RollKernel (Recipe)
set_option maxHeartbeats 1600000
set_option maxRecDepth 11000
variable {k:Nat} (a:Recipe .rect (2*k) (4*k+1)) (g:Design)

def coldPC := (WordBootComputed.program a g.ex 0 g.halt []).length

open Portal.Loop in
theorem coldPC_eq (go:Nat) :
    (WordBootComputed.program a g.ex go g.halt []).length=coldPC a g:=by
  have eql : (signals a.tab (board a.tab (WordBootComputed.prelude a.tab) go)).length=
      (signals a.tab (board a.tab (WordBootComputed.prelude a.tab) 0)).length:=by
    have boardEq:(board a.tab (WordBootComputed.prelude a.tab) go).length=
      (board a.tab (WordBootComputed.prelude a.tab) 0).length:=by
      simp only [board,List.length_append,WordAudit.Foreign.Weave.beginAt,List.length_singleton]
    simp only [signals,List.length_append,boardEq]
  simp only [WordBootComputed.program,coldPC,computed,fullProgram,writers,headPC,stationed,
    Portal.Loop.program,executable,library,anchor,List.length_append,eql]

theorem coldSplit (go:Nat) (t:List Code) :
    WordBootComputed.program a g.ex go g.halt t=
      WordBootComputed.program a g.ex go g.halt []++t:=
  computed_append a g.ex go g.halt [] t

theorem coldSize (go:Nat) (t:List Code) :
    (clockStart a g.ex go g.halt t).length=coldPC a g+t.length:=by
  unfold clockStart
  rw [coldSplit a g go t,List.length_append,coldPC_eq]

def warmDesign (target:Nat):Design:=
  {g with resume:=coldPC a g,init:=g.init++[.ordinary (.jump target)]}

theorem heat (x y:Nat):
    loopHead a (warmDesign a g x)=loopHead a (warmDesign a g y):=by
  unfold loopHead
  rw [campusLen rfl rfl rfl,campusLen rfl rfl rfl]
  have h:(clockStart a g.ex (coldPC a g) g.halt (warmDesign a g x).init).length=
      (clockStart a g.ex (coldPC a g) g.halt (warmDesign a g y).init).length:=by
    rw [coldSize,coldSize]
    simp only [warmDesign,List.length_append,List.length_singleton]
  simp only [warmDesign,Large.start,Large.headLen]
  simp only [warmDesign] at h
  rw [h]

def powered:=warmDesign a g (loopHead a (warmDesign a g 0))
def situate:=relocate a (powered a g)

theorem inserted:
    (situate a g).init=g.init++[.ordinary (.jump (loopHead a (situate a g)))]:=by
  have h:loopHead a (situate a g)=loopHead a (warmDesign a g 0):=heat a g _ _
  rw [h]
  rfl

open Repair.Reseat.Campus (lead badge) in
theorem coldProgram :
    ∃t:List Code, binary a g=WordBootComputed.program a g.ex g.resume g.halt (g.init++t):=by
  obtain ⟨back,h⟩:=(mount (a:=a) (c:=g) (b:=(binary a g).length) rfl Nat.lt_two_pow_self).clock
  let s:=g.init++badge a.tab (clockStart a g.ex g.resume g.halt g.init)++g.middle
  let l:=Repair.Reseat.Campus.lead a g.ex g.resume g.halt s
  let d:=meeting a g.ex g.resume g.halt l
  let extra:=recovery d g.alt++(g.through++block a (loopHead a g) (risePC a g) g.seedPc)
  have e:=WordBootWiredImage.cold_layout a g.ex g.resume g.halt d (d+12)
    (goTail a g.d (routePC a g) g.dest) l extra back
  let prog:=assembledClock a g.d g.ex g.resume g.halt g.alt (routePC a g) g.dest
    (risePC a g) g.seedPc g.init g.middle g.through back
  let t:=prog.drop (clockStart a g.ex g.resume g.halt l).length
  have z:binary a g=WordBootComputed.program a g.ex g.resume g.halt (l++t):=h.trans e
  unfold l Repair.Reseat.Campus.lead s at z
  simp only [List.append_assoc] at z
  exact ⟨_,z⟩

theorem situatedCold :
    ∃t:List Code,binary a (situate a g)=WordBootComputed.program a g.ex
      (coldPC a g) g.halt ((g.init++[.ordinary (.jump (loopHead a (situate a g)))])++t):=by
  obtain ⟨t,h⟩:=coldProgram a (situate a g)
  rw [inserted] at h
  exact ⟨t,h⟩

theorem situatedStart :
    ∃t:List Code,binary a (situate a g)=
      WordBootComputed.program a g.ex (coldPC a g) g.halt []++g.init++
        ((.ordinary (.jump (loopHead a (situate a g))))::t):=by
  obtain ⟨t,h⟩:=situatedCold a g
  refine ⟨t,?_⟩
  rw [h,coldSplit a g]
  simp only [List.append_assoc,List.cons_append,List.nil_append]

theorem situatedAt :
    At (situate a g).resume (g.init++[.ordinary (.jump (loopHead a (situate a g)))])
      (binary a (situate a g)):=by
  obtain ⟨t,h⟩:=situatedCold a g
  rw [coldSplit a g] at h
  exact ⟨_,t,(coldPC_eq a g (coldPC a g)).symm,h⟩

theorem situatedFront :
    ∃p t:List Code,p.length=(situate a g).dest ∧
      binary a (situate a g)=Restart.rearm a.tab p (loopHead a (situate a g))++t:=
  relocatedFront a (powered a g)

theorem situatedMount {b:Nat} (wide:Small b (binary a (situate a g)).length):
    Mounted a (situate a g) b (binary a (situate a g)):=mount rfl wide

theorem jumpPC :
    At ((situate a g).resume+g.init.length) [.ordinary (.jump (loopHead a (situate a g)))]
      (binary a (situate a g)):= ((situatedAt a g).split rfl).2

theorem situatedResume : (situate a g).resume=coldPC a g:=rfl

theorem situatedSeed : (situate a g).seedPc=g.seedPc:=rfl

theorem firstClock :
    (clockStart a (situate a g).ex (situate a g).resume (situate a g).halt
      (situate a g).init).length=coldPC a g+(g.init.length+1):=by
  rw [inserted]
  exact (coldSize a g (coldPC a g) _).trans
    (congrArg (coldPC a g+·) (List.length_append ..))

#print axioms firstClock
#print axioms situatedCold
#print axioms situatedStart
#print axioms situatedAt
#print axioms situatedMount
#print axioms inserted
end WordAudit.Clock.Agenda.Send.High.Grid
