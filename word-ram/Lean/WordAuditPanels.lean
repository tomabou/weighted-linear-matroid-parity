import WordAuditUnbolt
import WordAuditStock
import WordAuditWiring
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

def releasePC (start:Nat) :=
  start+WordAudit.Foreign.Weave.width (unbank 7)+WordAudit.Foreign.Weave.width copyDeck+1+23

def portals (front : List Code) := front ++ hub front.length (releasePC front.length)

def bootPart (front : List Code) (resume:Nat) :=
  front ++ (emit provision front.length ++ [.ordinary (.jump resume)])

abbrev wired (a : Recipe .rect (2*k) (4*k+1)) (front : List Code) (o:Exits)
    (resume exit:Nat) (back:List Code) :=
  fullProgram a (portals (bootPart front resume)) o exit back


theorem within {front back : List Code} {o:Exits} (cap:Small b front.length) :
    Lines b 0 front (fullProgram a front o exit back):=by
  refine ⟨by simpa,?_⟩
  intro i hi
  unfold fullProgram stationed program executable library anchor
  simp only [List.append_assoc,List.getD,Nat.zero_add,List.getElem?_append_left hi]

theorem panels {front back : List Code} {o : Exits} {resume : Nat}
    (cap : Small b ((portals (bootPart front resume)).length+144)) (stop : Small b exit) :
    let h := (bootPart front resume).length
    let pc := (portals (bootPart front resume)).length
    let q := wired a front o resume exit back
    Lines b front.length (emit provision front.length ++ [.ordinary (.jump resume)]) q ∧
    Lines b h (hub h (pc+23)) q ∧
    Doors b (pc+23) (retry pc o) q ∧
    Consult.Alias.Sequence a b (pc+5) (pc+111) (pc+124) (pc+14) (pc+23) exit q ∧
    Lines b pc Consult.save q := by
  have one := station (a:=a) (o:=o)
    (back:=writers a (portals (bootPart front resume)) o exit++back) cap stop
  have both:=within (a:=a) (o:=o) (exit:=exit) (back:=back)
    (cap.down (Nat.le_add_right (portals (bootPart front resume)).length _))
  unfold portals at both
  obtain ⟨first,second⟩:=WordAudit.Foreign.Notify.segments both
  unfold bootPart at first
  obtain ⟨_,boot⟩:=WordAudit.Foreign.Notify.segments first
  rw [Nat.zero_add] at boot second
  have size (xs:List Code) : releasePC xs.length=(portals xs).length+23:=by
    rw [portals,List.length_append,hub,List.length_append,dock,List.length_append,
      WordAudit.Foreign.Weave.span,WordAudit.Foreign.Weave.span]
    simp only [releasePC,List.length_cons,List.length_nil,Nat.add_assoc]
  conv at second =>
    arg 3
    rw [size]
  exact ⟨boot,second,one.1.doors,one.2⟩

#print axioms panels
end Portal.Loop
end WordRAM.FieldCPU
