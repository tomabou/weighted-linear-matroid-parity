import WordAuditPanels
import WordAuditCall
namespace WordRAM.FieldCPU
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open RollCode (pack Tape)
set_option maxHeartbeats 600000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n j k pc : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H : File b} {weights : Ix b→ Word b}
  {x y z : Ctrl F P} {q : List Code} {o : Out b f}
open StencilRelink (Buffer Frame)
open FiveStore (Store Op)
open FiveStoreBudget (tick credit adds forced)
open FiveBill (cells touches)
open RollKernel (Recipe)
open PortBill (physical)
open FiveBound (width)
variable {X Y : Tape F} {N w m D ret : Nat} {S T : FiveStore.Store F} {op : Op F}
  {front back : List Code} {a : Recipe .rect (2*k) (4*k+1)}

namespace Portal.Loop
open Joined (Exits exits)
open WordField.Painter (Job Rig Progress)
open WordField.Gate (blockCmd)
open ForestLine.Executable
variable {out : Exits} {exit : Nat} {job : Job}


open WordAudit.Foreign.Weave (hub dock copyDeck provision unbank)
open WordRAM.Native.Probe (Lines)


open WordAudit.Foreign.Weave (emit span)


open WordAudit.Foreign.Weave (atGate beginAt routeTo)
open StencilPort (header)
def board (t:TensorBlocks.Table) (front : List Code) (resume:Nat) :=
  front ++ beginAt t front.length resume

def links (t:TensorBlocks.Table) (front : List Code) :=
  front ++ atGate t front.length (releasePC (front.length+WordAudit.Foreign.Weave.width (routeTo (header t) true)))

abbrev arranged (a : Recipe .rect (2*k) (4*k+1)) (front : List Code) (o:Exits)
    (resume exit:Nat) (back:List Code) :=
  fullProgram a (links a.tab (board a.tab front resume)) o exit back

theorem lineCount (t:TensorBlocks.Table) (xs:List Code) :
    releasePC (xs.length+WordAudit.Foreign.Weave.width (routeTo (header t) true))=(links t xs).length+23:=by
  simp only [links,atGate,hub,dock,List.length_append,WordAudit.Foreign.Weave.span,
    releasePC,List.length_cons,List.length_nil,Nat.add_assoc]

theorem coherent {front back : List Code} {o : Exits} {resume : Nat}
    (cap : Small b ((links a.tab (board a.tab front resume)).length+144)) (stop : Small b exit) :
    let h := (board a.tab front resume).length
    let pc := (links a.tab (board a.tab front resume)).length
    let q := arranged a front o resume exit back
    Lines b front.length (beginAt a.tab front.length resume) q ∧
    Lines b h (atGate a.tab h (pc+23)) q ∧
    Doors b (pc+23) (retry pc o) q ∧
    Consult.Alias.Sequence a b (pc+5) (pc+111) (pc+124) (pc+14) (pc+23) exit q ∧
    Lines b pc Consult.save q := by
  have one := station (a:=a) (o:=o)
    (back:=writers a (links a.tab (board a.tab front resume)) o exit++back) cap stop
  have both:=within (a:=a) (o:=o) (exit:=exit) (back:=back)
    (cap.down (Nat.le_add_right (links a.tab (board a.tab front resume)).length _))
  unfold links at both
  obtain ⟨first,second⟩:=WordAudit.Foreign.Notify.segments both
  unfold board at first
  obtain ⟨_,boot⟩:=WordAudit.Foreign.Notify.segments first
  rw [Nat.zero_add] at boot second
  conv at second =>
    arg 3
    rw [lineCount]
  exact ⟨boot,second,one.1.doors,one.2⟩

#print axioms coherent
end Portal.Loop
end WordRAM.FieldCPU
