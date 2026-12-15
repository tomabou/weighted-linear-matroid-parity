import WordFieldRange
import WordFieldJoined
import WordAuditResident
import WordAuditNative
import WordThreadPick
/-! Shared address map for a physical release body, sender lookup,
gate, orientation and register restoration, read/test, all factor
generators and the common edit ports. There is one raw read site. -/
namespace WordRAM.FieldCPU
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open RollCode (pack Tape)
set_option maxHeartbeats 2000000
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

namespace Portal
open WordAudit.Foreign.Notify (segments)
open WordRAM.Native.Probe (Lines)

open Joined (Exits exits save reload)
open WordAudit.Foreign.Select (block)

def activate : List Code :=
  [.ordinary (.mov (.reg 6) (.reg 21)),.ordinary (.mov (.reg 9) (.reg 24))]

def control (pc : Nat) (o : Exits) :=
  [Code.ordinary (.iszero (.reg 1) o.zero)] ++ ([Code.ordinary (.jump o.appeal)] ++
  (save ++ (activate ++ (block (pc+8) (pc+68) (pc+73) ++ (reload o.found ++ (reload o.absent ++
  (Exact.ins (pc+78) o.failed (pc+91) ++ (Consult.gate (pc+91) o.failed ++
  (Consult.stepTo (pc+94) ++ Consult.restore)))))))))

def anchor (front : List Code) (o : Exits) :=
  front++control front.length o

def program (a : Recipe .rect (2*k) (4*k+1)) (front : List Code) (o : Exits)
    (back : List Code) :=
  executable a (anchor front o) (exits front.length o) back

structure Map (a : Recipe .rect (2*k) (4*k+1)) (b pc : Nat) (o : Exits) (q : List Code) : Prop where
  pick : Consult.Layout a b (pc+78) (pc+91) o.failed pc o.zero q
  yes : Lines b (pc+1) [.ordinary (.jump o.appeal)] q
  push : Lines b (pc+2) save q
  setup : Lines b (pc+6) activate q
  process : Lines b (pc+8) (block (pc+8) (pc+68) (pc+73)) q
  hit : Lines b (pc+68) (reload o.found) q
  miss : Lines b (pc+73) (reload o.absent) q

theorem assembled {o : Exits}
    (cap : Small b (front.length+110)) (bad : Small b o.failed) (zero : Small b o.zero) :
    Map a b front.length o (program a front o back) := by
  have len : (anchor front o).length=front.length+110 := by
    rw [anchor,List.length_append];rfl
  have low : Lines b front.length (control front.length o) (program a front o back) := by
    refine ⟨cap,?_⟩
    intro i hi
    unfold program executable library anchor
    simp only [List.append_assoc,List.getD,
      List.getElem?_append_right (Nat.le_add_right front.length i),Nat.add_sub_cancel_left,
      List.getElem?_append_left hi]
  unfold control at low
  obtain ⟨test,rest⟩:=segments low
  obtain ⟨yes,rest⟩:=segments rest
  obtain ⟨push,rest⟩:=segments rest
  obtain ⟨setup,rest⟩:=segments rest
  obtain ⟨process,rest⟩:=segments rest
  obtain ⟨hit,rest⟩:=segments rest
  obtain ⟨miss,rest⟩:=segments rest
  obtain ⟨search,rest⟩:=segments rest
  obtain ⟨gate,rest⟩:=segments rest
  obtain ⟨order,copy⟩:=segments rest
  have p:=corePort a (anchor front o) (exits front.length o) back .consult
  rw [len] at p
  exact ⟨⟨⟨cap.down (by omega),bad,cap.down (by omega),search.line⟩,gate,order,copy,p,test,
    cap.down (by omega),zero⟩,yes,push,setup,process,hit,miss⟩

#print axioms assembled
end Portal
end WordRAM.FieldCPU
