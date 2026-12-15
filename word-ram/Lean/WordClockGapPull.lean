import WordClockGapProbe
import WordAuditPaper
import WordAuditStroke
namespace WordAudit.Clock.Agenda.Gap.Pull
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}


def block:=read 14 22 ⋈ₛ read 5 14 ⋈ₛ copy 13 14 ⋈ₛ inc 13 ⋈ₛ read 13 13
def tape (lane:Bool):=if lane then
  read 15 23 ⋈ₛ copy 11 14 ⋈ₛ inc 11 ⋈ₛ inc 11 ⋈ₛ read 11 11 ⋈ₛ inc 11 ⋈ₛ read 11 11 ⋈ₛ inc 15 ⋈ₛ read 6 15 ⋈ₛ inc 15 ⋈ₛ read 4 15
  else read 15 23 ⋈ₛ read 11 15 ⋈ₛ inc 15 ⋈ₛ inc 15 ⋈ₛ copy 11 11 ⋈ₛ copy 11 11 ⋈ₛ copy 11 11 ⋈ₛ inc 15 ⋈ₛ read 6 15 ⋈ₛ inc 15 ⋈ₛ read 4 15
def keeps (j:Nat):Prop:=j≠5 ∧ j≠13 ∧ j≠14
def protects (j:Nat):Prop:=j≠4 ∧ j≠6 ∧ j≠11 ∧ j≠15

set_option linter.unusedSimpArgs false
theorem front (s:Slots) (lo:26<s (s 22)):
    ∃t,Draw block s t 5 ∧ t 14=s (s 22) ∧ t 5=s (s (s 22)) ∧ t 13=s (s (s 22)+1)
       ∧ ∀j,keeps j→t j=s j:=by
  refine ⟨_,Draw.join (Draw.op _ (.mov (.reg 14) (.ptr 22))) (Draw.join (Draw.op _ (.mov (.reg 5) (.ptr 14))) (Draw.join (Draw.op _ (.mov (.reg 13) (.reg 14))) (Draw.join (Draw.op _ (.inc 13)) (Draw.op _ (.mov (.reg 13) (.ptr 13)))))),?_,?_,?_,?_⟩
  all_goals simp [action,result,Foreign.Weave.target,port,write,
    show s (s 22)≠14 by omega,show s (s 22)+1≠5 by omega,
    show s (s 22)+1≠13 by omega,show s (s 22)+1≠14 by omega]
  intro j h;simp [h.1,h.2.1,h.2.2]

def priceAt (s:Slots) (lane:Bool):=if lane then s (s (s 14+2)+1) else s (s (s 23))
def dest (s:Slots) (lane up:Bool):=s (s (s 23)+(if lane then if up then 2 else 1 else if up then 4 else 3))
theorem fetch (s:Slots) (lane:Bool) (lo:26<s 14) (hi:26<s (s 14+2)) (top:26<s (s 23)):
    ∃t,Draw (tape lane) s t 11 ∧ t 11=priceAt s lane ∧ t 6=dest s lane false ∧ t 4=dest s lane true
      ∧ ∀j,protects j→t j=s j:=by
  have h00:s (s 23)≠15:=by omega
  have h01:s (s 23)+1≠15:=by omega
  have h02:s (s 23)+2≠15:=by omega
  have h03:s (s 23)+3≠15:=by omega
  have h04:s (s 23)+4≠15:=by omega
  have h10:s (s 23)≠11:=by omega
  have h11:s (s 23)+1≠11:=by omega
  have h12:s (s 23)+2≠11:=by omega
  have h13:s (s 23)+3≠11:=by omega
  have h14:s (s 23)+4≠11:=by omega
  have h20:s (s 23)≠6:=by omega
  have h21:s (s 23)+1≠6:=by omega
  have h22:s (s 23)+2≠6:=by omega
  have h23:s (s 23)+3≠6:=by omega
  have h24:s (s 23)+4≠6:=by omega
  cases lane
  · refine ⟨_,Draw.join (Draw.op _ (.mov (.reg 15) (.ptr 23))) (Draw.join (Draw.op _ (.mov (.reg 11) (.ptr 15))) (Draw.join (Draw.op _ (.inc 15)) (Draw.join (Draw.op _ (.inc 15)) (Draw.join (Draw.op _ (.mov (.reg 11) (.reg 11))) (Draw.join (Draw.op _ (.mov (.reg 11) (.reg 11))) (Draw.join (Draw.op _ (.mov (.reg 11) (.reg 11))) (Draw.join (Draw.op _ (.inc 15)) (Draw.join (Draw.op _ (.mov (.reg 6) (.ptr 15))) (Draw.join (Draw.op _ (.inc 15)) (Draw.op _ (.mov (.reg 4) (.ptr 15)))))))))))),?_,?_,?_,?_⟩
    all_goals simp [action,result,Foreign.Weave.target,port,write,Nat.add_assoc,priceAt,dest,
      show s 14+2≠11 by omega,show s 14+2≠15 by omega,show s (s 14+2)+1≠11 by omega,
      show s (s 14+2)+1≠15 by omega,h00,h01,h02,h03,h04,h10,h11,h12,h13,h14,h20,h21,h22,h23,h24]
    intro j h;simp [h.1,h.2.1,h.2.2.1,h.2.2.2]
  · refine ⟨_,Draw.join (Draw.op _ (.mov (.reg 15) (.ptr 23))) (Draw.join (Draw.op _ (.mov (.reg 11) (.reg 14))) (Draw.join (Draw.op _ (.inc 11)) (Draw.join (Draw.op _ (.inc 11)) (Draw.join (Draw.op _ (.mov (.reg 11) (.ptr 11))) (Draw.join (Draw.op _ (.inc 11)) (Draw.join (Draw.op _ (.mov (.reg 11) (.ptr 11))) (Draw.join (Draw.op _ (.inc 15)) (Draw.join (Draw.op _ (.mov (.reg 6) (.ptr 15))) (Draw.join (Draw.op _ (.inc 15)) (Draw.op _ (.mov (.reg 4) (.ptr 15)))))))))))),?_,?_,?_,?_⟩
    all_goals simp [action,result,Foreign.Weave.target,port,write,Nat.add_assoc,priceAt,dest,
      show s 14+2≠11 by omega,show s 14+2≠15 by omega,show s (s 14+2)+1≠11 by omega,
      show s (s 14+2)+1≠15 by omega,h00,h01,h02,h03,h04,h10,h11,h12,h13,h14,h20,h21,h22,h23,h24]
    intro j h;simp [h.1,h.2.1,h.2.2.1,h.2.2.2]
#print axioms front
#print axioms fetch
end WordAudit.Clock.Agenda.Gap.Pull
