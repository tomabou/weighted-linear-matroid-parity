import WordAuditRelay
import WordAuditMixed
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
open WordAudit.Foreign.Weave (driveAt stagedAt notifyParent salute)
open WordRAM.Native.Low32.Flat hiding physical
def signals (t:TensorBlocks.Table) (front : List Code) :=
  front ++ driveAt t front.length (releasePC (front.length+45+WordAudit.Foreign.Weave.width (routeTo (header t) true)))

abbrev computed (a : Recipe .rect (2*k) (4*k+1)) (front : List Code) (o:Exits)
    (resume exit:Nat) (back:List Code) :=
  fullProgram a (signals a.tab (board a.tab front resume)) o exit back

theorem driveCount (t:TensorBlocks.Table) (xs:List Code) :
    releasePC (xs.length+45+WordAudit.Foreign.Weave.width (routeTo (header t) true))=(signals t xs).length+23:=by
  have a:notifyParent.length=13:=rfl
  have b:(Shuttle.full (xs.length+13)).length=25:=rfl
  have c:salute.length=7:=rfl
  simp only [signals,driveAt,stagedAt,atGate,hub,dock,List.length_append,WordAudit.Foreign.Weave.span,
    releasePC,a,b,c,List.length_cons,List.length_nil]
  omega

theorem marshal {front back : List Code} {o : Exits} {resume : Nat}
    (cap : Small b ((signals a.tab (board a.tab front resume)).length+144)) (stop : Small b exit) :
    let h := (board a.tab front resume).length
    let pc := (signals a.tab (board a.tab front resume)).length
    let q := computed a front o resume exit back
    Lines b front.length (beginAt a.tab front.length resume) q ∧
    Lines b h (driveAt a.tab h (pc+23)) q ∧
    Doors b (pc+23) (retry pc o) q ∧
    Consult.Alias.Sequence a b (pc+5) (pc+111) (pc+124) (pc+14) (pc+23) exit q ∧
    Lines b pc Consult.save q := by
  have one := station (a:=a) (o:=o)
    (back:=writers a (signals a.tab (board a.tab front resume)) o exit++back) cap stop
  have both:=within (a:=a) (o:=o) (exit:=exit) (back:=back)
    (cap.down (Nat.le_add_right (signals a.tab (board a.tab front resume)).length _))
  unfold signals at both
  obtain ⟨first,second⟩:=WordAudit.Foreign.Notify.segments both
  unfold board at first
  obtain ⟨_,boot⟩:=WordAudit.Foreign.Notify.segments first
  rw [Nat.zero_add] at boot second
  conv at second =>
    arg 3
    rw [driveCount]
  exact ⟨boot,second,one.1.doors,one.2⟩

#print axioms marshal
end Portal.Loop
end WordRAM.FieldCPU
