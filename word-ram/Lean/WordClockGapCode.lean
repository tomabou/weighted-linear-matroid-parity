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


def offset (lane up:Bool):Nat:=
  if lane then if up then 2 else 1 else if up then 4 else 3
def header:= read 13 8 ⋈ₛ read 14 13
def showArgs (lane:Bool):=copy 15 10 ⋈ₛ dec 15 ⋈ₛ read 15 15 ⋈ₛ inc 15 ⋈ₛ
  copy 16 (if lane then 13 else 14) ⋈ₛ (if lane then inc 16 else copy 16 16)
def recoil:=dec 10 ⋈ₛ dec 10 ⋈ₛ dec 10
def tap (a:Bool):=if a then inc 14 else copy 14 14
def retire (lane up:Bool):=inc 14 ⋈ₛ tap (!lane || up) ⋈ₛ tap (!lane) ⋈ₛ tap (!lane && up) ⋈ₛ
  emitAt 14 10 ⋈ₛ inc 8 ⋈ₛ inc 8 ⋈ₛ inc 8

def guard (up:Bool):Nat:=if up then 31 else 9
def chosen (pc:Nat) (hit:Bool):=if hit then pc+18 else pc+14
def testCode (pc:Nat) (up:Bool):List Code:=
  [.prepare (plan up),.branch Alias.digitRow Alias.compareGram (chosen pc (!up))]
def branch (pc:Nat) (up:Bool):List Code:=[.ordinary (.jump (chosen pc up))]
def halt (pc:Nat):List Code:=[.ordinary (.le (.reg 9) (.reg 8) (pc+27))]
def exhausted (pc:Nat):List Code:=[.ordinary (.le (.reg 10) (.reg 11) (pc+18))]
def bypass (pc:Nat) (up:Bool):List Code:=[.ordinary (.le (.reg (guard up)) (.reg 2) (pc+18))]
def ret (pc:Nat):List Code:=[.ordinary (.jump pc)]
def code (pc:Nat) (lane up:Bool):List Code:=
  halt pc ++ (emit header (pc+1) ++ (exhausted pc ++ (bypass pc up ++
    (emit (showArgs lane) (pc+5) ++ (testCode pc up ++ (branch pc up ++
      (emit recoil (pc+14) ++ (ret pc ++ (emit (retire lane up) (pc+18) ++ ret pc)))))))))

structure Layout (b pc:Nat) (lane up:Bool) (prog:List Code):Prop where
  cap:Small b (pc+27)
  first:Lines b pc (halt pc) prog
  heads:Lines b (pc+1) (emit header (pc+1)) prog
  empty:Lines b (pc+3) (exhausted pc) prog
  miss:Lines b (pc+4) (bypass pc up) prog
  read:Lines b (pc+5) (emit (showArgs lane) (pc+5)) prog
  sign:Lines b (pc+11) (testCode pc up) prog
  jump:Lines b (pc+13) (branch pc up) prog
  back:Lines b (pc+14) (emit recoil (pc+14)) prog
  j₀:Lines b (pc+17) (ret pc) prog
  save:Lines b (pc+18) (emit (retire lane up) (pc+18)) prog
  j₁:Lines b (pc+26) (ret pc) prog

theorem placed (L:Lines b pc (code pc lane up) prog):Layout b pc lane up prog:=by
  have w₁:width (showArgs lane)=6:=by cases lane<;>decide
  have w₂:width (retire lane up)=8:=by cases lane<;>cases up<;>decide
  rw [code] at L
  obtain ⟨a₀,r⟩:=Foreign.Notify.segments L
  obtain ⟨a₁,r⟩:=Foreign.Notify.segments r
  rw [span,show width header=2 by rfl] at r
  obtain ⟨a₂,r⟩:=Foreign.Notify.segments r
  obtain ⟨a₃,r⟩:=Foreign.Notify.segments r
  obtain ⟨a₄,r⟩:=Foreign.Notify.segments r
  rw [span,w₁] at r
  obtain ⟨a₅,r⟩:=Foreign.Notify.segments r
  obtain ⟨a₆,r⟩:=Foreign.Notify.segments r
  obtain ⟨a₇,r⟩:=Foreign.Notify.segments r
  rw [span,show width recoil=3 by rfl] at r
  obtain ⟨a₈,r⟩:=Foreign.Notify.segments r
  obtain ⟨a₉,r⟩:=Foreign.Notify.segments r
  rw [span,w₂] at r
  exact ⟨r.cap,a₀,a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,r⟩

def out (j:Nat):Prop:=j<13 ∨ 16<j
theorem peek (s:Slots) (h:16<s (s 8)):
    ∃t,Draw header s t 2 ∧ t 13=s (s 8) ∧ t 14=s (s (s 8)) ∧ (∀j,out j→t j=s j)
:=by
  refine ⟨_,Draw.join (Draw.op s (.mov (.reg 13) (.ptr 8)))
    (Draw.op _ (.mov (.reg 14) (.ptr 13))),?_,?_,?_⟩
  · simp [action,port,result,Foreign.Weave.target,write]
  · simp [action,port,result,Foreign.Weave.target,write,show s (s 8)≠13 by omega]
  intro j off;unfold out at off
  simp [action,port,Foreign.Weave.target,write,show j≠13 by omega,show j≠14 by omega]

theorem roll (s:Slots):
    ∃t,Draw recoil s t 3 ∧ t 10=s 10-3 ∧ ∀j,j≠10→t j=s j:=by
  refine ⟨_,Draw.join (Draw.op s (.dec 10)) (Draw.join (Draw.op _ (.dec 10)) (Draw.op _ (.dec 10))),?_,?_⟩
  · simp [action,result,Foreign.Weave.target,write];omega
  intro j hn
  simp [action,Foreign.Weave.target,write,hn]
#print axioms placed
end WordAudit.Clock.Agenda.Gap
