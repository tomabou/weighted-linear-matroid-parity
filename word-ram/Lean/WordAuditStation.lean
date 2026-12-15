import WordFieldAlias
import WordAuditCycle
/-! Explicit shared executable for the alias resolver and the full dyadic release. -/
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

namespace Portal.Loop
open WordAudit.Foreign.Notify (segments)
open WordRAM.Native.Probe (Lines)

open Joined (Exits exits save reload)
open WordAudit.Foreign.Weave (cycle)

def activate : List Code :=
  [.ordinary (.mov (.reg 6) (.reg 25)),.ordinary (.mov (.reg 9) (.reg 24))]



def control (pc : Nat) (o : Exits) :=
  [Code.ordinary (.iszero (.reg 1) o.zero)] ++ ([Code.ordinary (.jump o.appeal)] ++
  (save ++ (activate ++ (cycle (pc+8) (pc+78) (pc+83) ++ (reload o.found ++ (reload o.absent ++
  (Exact.ins (pc+88) o.failed (pc+101) ++ ([Consult.Alias.readHeader] ++ (Consult.gate (pc+102) o.failed ++
  (Consult.stepTo (pc+105) ++ Consult.restore))))))))))

def anchor (front : List Code) (o : Exits) :=
  front++control front.length o

def program (a : Recipe .rect (2*k) (4*k+1)) (front : List Code) (o : Exits)
    (back : List Code) :=
  executable a (anchor front o) (exits front.length o) back

structure Map (a : Recipe .rect (2*k) (4*k+1)) (b pc : Nat) (o : Exits) (q : List Code) : Prop where
  pick : Consult.Alias.Layout a b (pc+88) (pc+101) o.failed pc o.zero q
  yes : Lines b (pc+1) [.ordinary (.jump o.appeal)] q
  push : Lines b (pc+2) save q
  setup : Lines b (pc+6) activate q
  process : Lines b (pc+8) (cycle (pc+8) (pc+78) (pc+83)) q
  hit : Lines b (pc+78) (reload o.found) q
  miss : Lines b (pc+83) (reload o.absent) q

theorem assembled {o : Exits}
    (cap : Small b (front.length+121)) (bad : Small b o.failed) (zero : Small b o.zero) :
    Map a b front.length o (program a front o back) := by
  have len : (anchor front o).length=front.length+121 := by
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
  obtain ⟨header,rest⟩:=segments rest
  obtain ⟨gate,rest⟩:=segments rest
  obtain ⟨order,copy⟩:=segments rest
  have p:=corePort a (anchor front o) (exits front.length o) back .consult
  rw [len] at p
  exact ⟨⟨⟨cap.down (by omega),bad,cap.down (by omega),search.line⟩,header,gate,order,copy,p,test,
    cap.down (by omega),zero⟩,yes,push,setup,process,hit,miss⟩

def roster (pc exit : Nat) :=
  Consult.save ++ (Consult.lead (pc+111) exit ++
    (Consult.save ++ Consult.repeatAt (pc+5)))

def stationed {k : Nat} (a : Recipe .rect (2*k) (4*k+1)) (front : List Code)
    (o : Exits) (exit : Nat) (back : List Code) :=
  program a (front ++ roster front.length exit) (retry front.length o) back

theorem station {b k exit : Nat} {a : Recipe .rect (2*k) (4*k+1)}
    {front back : List Code} {o : Exits}
    (cap : Small b (front.length+144)) (stop : Small b exit) :
    let pc := front.length
    let q := stationed a front o exit back
    Map a b (pc+23) (retry pc o) q ∧
    Consult.Alias.Sequence a b (pc+5) (pc+111) (pc+124) (pc+14) (pc+23) exit q ∧
    Lines b pc Consult.save q := by
  let pc := front.length
  let q := stationed a front o exit back
  have len : (front ++ roster pc exit).length=pc+23 := by rw [List.length_append];rfl
  have placed : Map a b (pc+23) (retry pc o) q := by
    have m := assembled (a:=a) (front:=front++roster pc exit)
      (back:=back) (o:=retry pc o) (b:=b)
      (by rw [len];exact cap)
      (cap.down (show pc+19≤pc+144 by omega))
      (cap.down (show pc+14≤pc+144 by omega))
    rw [len] at m;exact m
  have more : Lines b pc (roster pc exit) q := by
    refine ⟨cap.down (show pc+23≤pc+144 by omega),?_⟩
    intro i hi
    unfold pc at hi
    unfold q stationed program executable library anchor pc
    simp only [List.append_assoc,List.getD,
      List.getElem?_append_right (Nat.le_add_right front.length i),Nat.add_sub_cancel_left,
      List.getElem?_append_left hi]
  unfold roster at more
  obtain ⟨first,rest⟩ := segments more
  obtain ⟨lead,rest⟩ := segments rest
  obtain ⟨again,inc⟩ := segments rest
  exact ⟨placed,⟨placed.pick,lead,again,inc,cap.down (by omega),stop⟩,first⟩

#print axioms station
end Portal.Loop
end WordRAM.FieldCPU
