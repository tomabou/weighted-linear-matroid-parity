import WordAuditHook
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


open WordAudit.Foreign.Weave (dock copyDeck)
open WordRAM.Native.Probe (Lines)

def preface (front : List Code) :=
  front ++ dock front.length (front.length + WordAudit.Foreign.Weave.width copyDeck + 1 + 23)

abbrev readyProgram (a : Recipe .rect (2*k) (4*k+1)) (front : List Code)
    (o : Exits) (exit : Nat) (back : List Code) :=
  fullProgram a (preface front) o exit back

theorem visited {front back : List Code} {o : Exits}
    (cap : Small b ((preface front).length+144)) (stop : Small b exit) :
    let pc := (preface front).length
    let q := readyProgram a front o exit back
    Lines b front.length (dock front.length (pc+23)) q ∧
    Doors b (pc+23) (retry pc o) q ∧
    Consult.Alias.Sequence a b (pc+5) (pc+111) (pc+124) (pc+14) (pc+23) exit q ∧
    Lines b pc Consult.save q := by
  have one := station (a:=a) (o:=o) (back:=writers a (preface front) o exit++back) cap stop
  refine ⟨?_,one.1.doors,one.2⟩
  let w:=WordAudit.Foreign.Weave.width copyDeck
  have len:(preface front).length=front.length+w+1 := by
    rw [preface,List.length_append,dock,List.length_append,WordAudit.Foreign.Weave.span]
    simp only [List.length_cons,List.length_nil,Nat.zero_add,Nat.add_assoc,w]
  rw [len]
  have enough : Small b (front.length+(dock front.length (front.length+w+1+23)).length) := by
    unfold dock
    rw [List.length_append,WordAudit.Foreign.Weave.span]
    exact cap.down (by simp only [List.length_cons,List.length_nil,Nat.zero_add];unfold w at len;omega)
  refine ⟨enough,?_⟩
  intro i hi
  unfold w at hi ⊢
  unfold readyProgram fullProgram stationed program executable library anchor preface
  simp only [List.append_assoc,List.getD,
    List.getElem?_append_right (Nat.le_add_right front.length i),Nat.add_sub_cancel_left,
    List.getElem?_append_left hi]

#print axioms visited
end Portal.Loop
end WordRAM.FieldCPU
