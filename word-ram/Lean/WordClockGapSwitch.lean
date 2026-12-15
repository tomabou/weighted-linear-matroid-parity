import WordClockGapProbe
import WordAuditPaper
import WordAuditStroke
namespace WordAudit.Clock.Agenda.Gap
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}


namespace Switch
def step (forward:Bool):=if forward then 5 else 3
def action₀ (forward:Bool):=emitAt 22 24 ⋈ₛ (if forward then emitAt 24 25 else copy 25 25) ⋈ₛ
  inc 22 ⋈ₛ inc 22 ⋈ₛ inc 24 ⋈ₛ inc 24 ⋈ₛ inc 24 ⋈ₛ
  (if forward then inc 24 else copy 24 24) ⋈ₛ (if forward then inc 24 else copy 24 24) ⋈ₛ inc 25
def script (forward:Bool):=Plot.loop 22 23 (action₀ forward)

def kept (j:Nat):Prop:=j≠22 ∧ j≠24 ∧ j≠25
variable {forward:Bool}
set_option linter.unusedSimpArgs false
theorem unit (s:Slots) (forward:Bool) (lo:31<s 22) (lo':31<s 24) (sep:s 22≠s 24):
    ∃t,Draw (action₀ forward) s t 10 ∧ t 22=s 22+2 ∧ t 24=s 24+step forward ∧ t 25=s 25+1 ∧
    t (s 22)=s 24 ∧ (forward=true→t (s 24)=s 25) ∧
    ∀j,kept j→j≠s 22→(forward=true→j≠s 24)→t j=s j:=by
  have a1:s 22≠22:=by omega
  have a2:s 22≠24:=by omega
  have a3:s 22≠25:=by omega
  have b1:s 24≠22:=by omega
  have b2:s 24≠24:=by omega
  have b3:s 24≠25:=by omega
  cases forward
  · refine ⟨_,Draw.join (Draw.op _ (.mov (.ptr 22) (.reg 24))) (Draw.join (Draw.op _ (.mov (.reg 25) (.reg 25))) (Draw.join (Draw.op _ (.inc 22)) (Draw.join (Draw.op _ (.inc 22)) (Draw.join (Draw.op _ (.inc 24)) (Draw.join (Draw.op _ (.inc 24)) (Draw.join (Draw.op _ (.inc 24)) (Draw.join (Draw.op _ (.mov (.reg 24) (.reg 24))) (Draw.join (Draw.op _ (.mov (.reg 24) (.reg 24))) (Draw.op _ (.inc 25)))))))))),?_,?_,?_,?_,?_,?_⟩
    all_goals simp [step,action,result,Foreign.Weave.target,port,write,sep,Ne.symm sep,
      a1,a2,a3,b1,b2,b3,Ne.symm a1,Ne.symm a2,Ne.symm a3,Ne.symm b1,Ne.symm b2,Ne.symm b3,Nat.add_assoc]
    intro j h c ;simp [h.1,h.2.1,h.2.2,c]
  · refine ⟨_,Draw.join (Draw.op _ (.mov (.ptr 22) (.reg 24))) (Draw.join (Draw.op _ (.mov (.ptr 24) (.reg 25))) (Draw.join (Draw.op _ (.inc 22)) (Draw.join (Draw.op _ (.inc 22)) (Draw.join (Draw.op _ (.inc 24)) (Draw.join (Draw.op _ (.inc 24)) (Draw.join (Draw.op _ (.inc 24)) (Draw.join (Draw.op _ (.inc 24)) (Draw.join (Draw.op _ (.inc 24)) (Draw.op _ (.inc 25)))))))))),?_,?_,?_,?_,?_,?_⟩
    all_goals simp [step,action,result,Foreign.Weave.target,port,write,sep,Ne.symm sep,
      a1,a2,a3,b1,b2,b3,Ne.symm a1,Ne.symm a2,Ne.symm a3,Ne.symm b1,Ne.symm b2,Ne.symm b3,Nat.add_assoc]
    intro j h c d;simp [h.1,h.2.1,h.2.2,c,d]
#print axioms unit
end Switch
end WordAudit.Clock.Agenda.Gap
