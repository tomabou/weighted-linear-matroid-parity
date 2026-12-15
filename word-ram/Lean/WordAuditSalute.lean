import WordAuditCall
/-! The caller supplies a live-axis directory, not the chosen set or the answer. -/
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2300000
set_option maxRecDepth 5800
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {a : Ready sc u x} {b : Bill} {D E G : Record} {bs : List Bill}

open PortChart.Exit.Reopen (H)
open PortChart.Exit.Reopen.Gauge (Docket)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open ParityPriceRead (Enc)
open WordRAM
open WordGram (Terms combination)
variable {m k j i r w b v:Nat} {mem:Mem b} {ρ:Env b}

namespace Foreign.Weave
open WordAudit.Foreign.Select
open WordAudit.Foreign.Merge
open WordRAM.Native WordRAM.Ordinary
variable {top c g d f:Nat} {name:Nat→Nat} {tag:Nat→Nat→Int}
   {mapping:Coord→Option Nat} {V:Store} {δ:ParityPrice.Lex P}
   {σ:State b f} {H:File b} {C:Codec F f} {I:InputROM b f} {prog:List Code}

open WordRAM.Native.Probe (index set Lines nextpc setpc set_ok set_keep)
variable {pc done dst a₀ z₀ src pos q:Nat} {τ:State b f} {xs ys:List Nat}

variable {start stop base n left right:Nat}


open WordOrbit.Address (axes)

open WordAudit.Anchor (Pinned matrix bid)
open WordOrbit.Raw (LowBank)
open PortChart.Exit.Doorway (Sites)
open FiveIndexCost (depth)
variable {buf:Nat→Nat→Int} {Y:File b} {cursor p miss front:Nat}


open WordRAM.FieldCPU (Driver Start env)
open WordRAM.FieldCPU.Arena (Shown)
open WordRAM.FieldCPU.Portal (Holes dest)
open WordRAM.FieldCPU.Portal.Loop (Armed enter complete Doors)
open WordRAM.FieldCPU.Joined (Exits)
open StencilRelink (Buffer)
open RollCode (Tape pack)
variable {X:Tape F} {ctrl:Ctrl F P} {seed:Nat} {out:Exits}
   {recipe:RollKernel.Recipe .rect (2*seed) (4*seed+1)} {S:FiveStore.Store F}
   {N W ptr:Nat} {weights : Ix b→Word b}
   {es : List (FiveStore.Op F)} {bills reads host : Nat} {post : Machine b f→Prop}


open WordRAM.Native.Pane (Directory address order)
open RollCode (Tape)
variable {R B A:Nat}

def salute : List Code := [.lit .scale 1,.lit .terms 2,.lit .blocks 3,.lit .seen 5,.lit .width 1,.lit .old (-1),.capture .dig (.reg 17)]
def armed (H:File b) (c:Nat) := (Notify.mark (Notify.mark (Notify.mark (Notify.mark (Notify.mark (Notify.mark (Notify.mark H .scale 1) .terms 2) .blocks 3) .seen 5) .width 1) .old (-1)) .dig c)

theorem welcome (L:Lines b pc salute prog) (atPc:σ.pc.val=pc)
    (small:Small b 17) (child:index σ 17=c) :
    Run C I prog ⟨σ,H⟩ (.step ⟨go σ (pc+7),armed H c⟩) 9 ∧
    Regs (armed H c).env c ∧ Call (armed H c).env 2 3 1 := by
  have cap:Small b (pc+7):=L.cap
  have f1:Fits b 1:=small.down (by decide:1≤17)
  have f2:Fits b 2:=small.down (by decide:2≤17)
  have f3:Fits b 3:=small.down (by decide:3≤17)
  have f5:Fits b 5:=small.down (by decide:5≤17)
  have fx:Fits b (-1):=small.down (by decide:1≤17)
  have fc:Fits b c:=nat_fits (child ▸ inside σ 17)
  let Y1:=Notify.mark H .scale 1
  let s1:=next σ
  have p1:s1.pc.val=pc+1:=nextpc atPc (cap.down (by omega))
  have a0:WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨s1,Y1⟩) 1:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    have e:=L.line 0 (show 0<7 by decide)
    rw [Nat.add_zero] at e
    rw [atPc,e]
    exact Do.lit .scale f1
  let Y2:=Notify.mark Y1 .terms 2
  let s2:=next s1
  have p2:s2.pc.val=pc+2:=nextpc p1 (cap.down (by omega))
  have a1:WordRAM.Native.Tick C I prog ⟨s1,Y1⟩ (.step ⟨s2,Y2⟩) 1:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [p1,L.line 1 (show 1<7 by decide)]
    exact Do.lit .terms f2
  let Y3:=Notify.mark Y2 .blocks 3
  let s3:=next s2
  have p3:s3.pc.val=pc+3:=nextpc p2 (cap.down (by omega))
  have a2:WordRAM.Native.Tick C I prog ⟨s2,Y2⟩ (.step ⟨s3,Y3⟩) 1:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [p2,L.line 2 (show 2<7 by decide)]
    exact Do.lit .blocks f3
  let Y4:=Notify.mark Y3 .seen 5
  let s4:=next s3
  have p4:s4.pc.val=pc+4:=nextpc p3 (cap.down (by omega))
  have a3:WordRAM.Native.Tick C I prog ⟨s3,Y3⟩ (.step ⟨s4,Y4⟩) 1:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [p3,L.line 3 (show 3<7 by decide)]
    exact Do.lit .seen f5
  let Y5:=Notify.mark Y4 .width 1
  let s5:=next s4
  have p5:s5.pc.val=pc+5:=nextpc p4 (cap.down (by omega))
  have a4:WordRAM.Native.Tick C I prog ⟨s4,Y4⟩ (.step ⟨s5,Y5⟩) 1:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [p4,L.line 4 (show 4<7 by decide)]
    exact Do.lit .width f1
  let Y6:=Notify.mark Y5 .old (-1)
  let s6:=next s5
  have p6:s6.pc.val=pc+6:=nextpc p5 (cap.down (by omega))
  have a5:WordRAM.Native.Tick C I prog ⟨s5,Y5⟩ (.step ⟨s6,Y6⟩) 1:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [p5,L.line 5 (show 5<7 by decide)]
    exact Do.lit .old fx
  let Y7:=Notify.mark Y6 .dig c
  let s7:=next s6
  have p7:s7.pc.val=pc+7:=nextpc p6 (cap.down (by omega))
  have a6:WordRAM.Native.Tick C I prog ⟨s6,Y6⟩ (.step ⟨s7,Y7⟩) 3:=by
    unfold WordRAM.Native.Tick WordRAM.Native.fetch
    rw [p6,L.line 6 (show 6<7 by decide)]
    have a:=Do.capture (C:=C) (I:=I) (σ:=s6) (H:=Y6) .dig (.reg 17)
    rw [show labelAt s6 (.reg 17)=c from child] at a
    exact a
  have r0:atReg (armed H c).env .scale 1:=by
    simp [armed,Notify.mark,WordRAM.bind,atReg,decode f1]
  have r1:atReg (armed H c).env .terms 2:=by
    simp [armed,Notify.mark,WordRAM.bind,atReg,decode f2]
  have r2:atReg (armed H c).env .blocks 3:=by
    simp [armed,Notify.mark,WordRAM.bind,atReg,decode f3]
  have r3:atReg (armed H c).env .seen 5:=by
    simp [armed,Notify.mark,WordRAM.bind,atReg,decode f5]
  have r4:atReg (armed H c).env .width 1:=by
    simp [armed,Notify.mark,WordRAM.bind,atReg,decode f1]
  have r5:atReg (armed H c).env .old (-1):=by
    simp [armed,Notify.mark,WordRAM.bind,atReg,decode fx]
  have r6:atReg (armed H c).env .dig c:=by
    simp [armed,Notify.mark,WordRAM.bind,atReg,decode fc]
  have path:Run C I prog ⟨σ,H⟩ (.step ⟨s7,Y7⟩) 9 :=
    .more a0 (.more a1 (.more a2 (.more a3 (.more a4 (.more a5 (.one a6))))))
  rw [show s7=go σ (pc+7) from stepEq p7 rfl rfl rfl] at path
  exact ⟨path,⟨r6,r0,r1,r3,r5⟩,r1,r2,r4⟩

#print axioms welcome
end Foreign.Weave
end WordAudit
