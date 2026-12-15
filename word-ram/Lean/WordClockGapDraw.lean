import WordClockGapCode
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


set_option linter.unusedSimpArgs false
theorem shown (s:Slots) (lane:Bool) (h:17<s 10):
    ∃t, Draw (showArgs lane) s t 6 ∧ t 15=s (s 10-1)+1 ∧ t 16=(if lane then s 13+1 else s 14)
      ∧ ∀j,j≠15→j≠16→t j=s j:=by
  have off:s 10-1≠15:=by omega
  cases lane
  · refine ⟨_,Draw.join (Draw.op _ (.mov (.reg 15) (.reg 10))) (Draw.join (Draw.op _ (.dec 15)) (Draw.join (Draw.op _ (.mov (.reg 15) (.ptr 15))) (Draw.join (Draw.op _ (.inc 15)) (Draw.join (Draw.op _ (.mov (.reg 16) (.reg 14))) (Draw.op _ (.mov (.reg 16) (.reg 16))))))),?_,?_,?_⟩
    all_goals simp [action,result,Foreign.Weave.target,port,write,off]
    intro j a b; simp [a,b]
  · refine ⟨_,Draw.join (Draw.op _ (.mov (.reg 15) (.reg 10))) (Draw.join (Draw.op _ (.dec 15)) (Draw.join (Draw.op _ (.mov (.reg 15) (.ptr 15))) (Draw.join (Draw.op _ (.inc 15)) (Draw.join (Draw.op _ (.mov (.reg 16) (.reg 13))) (Draw.op _ (.inc 16)))))),?_,?_,?_⟩
    all_goals simp [action,result,Foreign.Weave.target,port,write,off]
    intro j a b; simp [a,b]

def slot (s:Slots) (lane up:Bool):=s 14+offset lane up
theorem stamp (s:Slots) (lane up:Bool) (h:16<s 14):
    ∃t, Draw (retire lane up) s t 8 ∧ t 8=s 8+3 ∧ t (slot s lane up)=s 10
      ∧ ∀j,j≠8→j≠14→j≠slot s lane up→t j=s j:=by
  have simp1 (d:Nat):s 14+d≠8:=by omega
  have simp2 (d:Nat):8≠s 14+d:=by omega
  cases lane <;>cases up
  · refine ⟨_,Draw.join (Draw.op _ (.inc 14)) (Draw.join (Draw.op _ (.inc 14)) (Draw.join (Draw.op _ (.inc 14)) (Draw.join (Draw.op _ (.mov (.reg 14) (.reg 14))) (Draw.join (Draw.op _ (.mov (.ptr 14) (.reg 10))) (Draw.join (Draw.op _ (.inc 8)) (Draw.join (Draw.op _ (.inc 8)) (Draw.op _ (.inc 8)))))))),?_,?_,?_⟩
    all_goals simp [slot,offset,action,result,Foreign.Weave.target,port,write,simp1,simp2,Nat.add_assoc]
    intro j a b c;simp [a,b,c]
  · refine ⟨_,Draw.join (Draw.op _ (.inc 14)) (Draw.join (Draw.op _ (.inc 14)) (Draw.join (Draw.op _ (.inc 14)) (Draw.join (Draw.op _ (.inc 14)) (Draw.join (Draw.op _ (.mov (.ptr 14) (.reg 10))) (Draw.join (Draw.op _ (.inc 8)) (Draw.join (Draw.op _ (.inc 8)) (Draw.op _ (.inc 8)))))))),?_,?_,?_⟩
    all_goals simp [slot,offset,action,result,Foreign.Weave.target,port,write,simp1,simp2,Nat.add_assoc]
    intro j a b c;simp [a,b,c]
  · refine ⟨_,Draw.join (Draw.op _ (.inc 14)) (Draw.join (Draw.op _ (.mov (.reg 14) (.reg 14))) (Draw.join (Draw.op _ (.mov (.reg 14) (.reg 14))) (Draw.join (Draw.op _ (.mov (.reg 14) (.reg 14))) (Draw.join (Draw.op _ (.mov (.ptr 14) (.reg 10))) (Draw.join (Draw.op _ (.inc 8)) (Draw.join (Draw.op _ (.inc 8)) (Draw.op _ (.inc 8)))))))),?_,?_,?_⟩
    all_goals simp [slot,offset,action,result,Foreign.Weave.target,port,write,simp1,simp2,Nat.add_assoc]
    intro j a b c;simp [a,b,c]
  · refine ⟨_,Draw.join (Draw.op _ (.inc 14)) (Draw.join (Draw.op _ (.inc 14)) (Draw.join (Draw.op _ (.mov (.reg 14) (.reg 14))) (Draw.join (Draw.op _ (.mov (.reg 14) (.reg 14))) (Draw.join (Draw.op _ (.mov (.ptr 14) (.reg 10))) (Draw.join (Draw.op _ (.inc 8)) (Draw.join (Draw.op _ (.inc 8)) (Draw.op _ (.inc 8)))))))),?_,?_,?_⟩
    all_goals simp [slot,offset,action,result,Foreign.Weave.target,port,write,simp1,simp2,Nat.add_assoc]
    intro j a b c;simp [a,b,c]

#print axioms stamp
end WordAudit.Clock.Agenda.Gap
