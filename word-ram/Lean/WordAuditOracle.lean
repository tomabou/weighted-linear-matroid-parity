



import WordAuditIntake
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 390000
set_option maxRecDepth 1100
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
open WordRAM.FieldCPU.Gauss (arena high)
open StencilPort (header)
open PortChart (Job)
variable {R B A resume:Nat} {job:Job F P} {tab:TensorBlocks.Table}




open PortEpoch.Physical.Sparse (bitReal)

open WordAudit.Sensor (Control Progress)
variable {h:Mem b} {t:WordAudit.Tick F P} {bill:Bill}

open WordRAM.Native.Low32
open WordRAM.Native.Low32.Flat hiding axes
open WordRAM.Native.Low32.Flat.Freeze (passage)



def notifyParent : List Code:=[.lit .labels 1,.lit .scale (-1),.capture .dig (.reg 14),.lit .width 0,.compute false .tj Shuttle.physical,.lit .scale 1,.lit .old (-1),.lit .blocks 3,.lit .blk 4,.capture .outer (.reg 16),.capture .inner (.reg 14),.capture .labels (.reg 15),.execute true Sensor.paint]

variable {e l:Nat}
theorem liftTip (L:Lines b pc notifyParent prog) (apex:Shuttle.Apex H.main k l)
    (small:Small b 66) (ref2:index σ 14=k) :
    ∃Y q,passage C I σ prog pc 0 5 H Y q ∧ Y.main=H.main ∧ Y.aux=H.aux ∧
       atReg Y.env .tj l ∧ q≤96:=by
  let Y1:=Freeze.setReg H .labels 1
  have a0:passage C I σ prog pc 0 1 H Y1 1:=
    Shuttle.pass (op:=.lit .labels 1) L ⟨by decide,rfl⟩ (Do.lit _ (show Fits b 1 from small.down (by decide:1≤66)))
  let Y2:=Freeze.setReg Y1 .scale (-1)
  have a1:passage C I σ prog pc 1 2 Y1 Y2 1:=
    Shuttle.pass (op:=.lit .scale (-1)) L ⟨by decide,rfl⟩ (Do.lit _ (show Fits b (-1) from small.down (by decide:1≤66)))
  let Y3:=Freeze.setReg Y2 .dig k
  have a2:passage C I σ prog pc 2 3 Y2 Y3 3:=
    Shuttle.grab (reg:=.dig) L ⟨by decide,rfl⟩ ref2
  let Y4:=Freeze.setReg Y3 .width 0
  have a3:passage C I σ prog pc 3 4 Y3 Y4 1:=
    Shuttle.pass (op:=.lit .width 0) L ⟨by decide,rfl⟩ (Do.lit _ (show Fits b 0 from small.down (by decide:0≤66)))
  have cnt:atReg Y1.env .labels (1:Nat):=one_bound (small.down (by decide))
  have neg:atReg Y2.env .scale (-1):=by
    have f:Fits b (-1):=small.down (by decide:1≤66)
    simp [Y2,Freeze.setReg,WordRAM.bind,atReg,decode f]
  have head:atReg Y3.env .dig k:=one_bound (ref2 ▸ inside σ 14)
  have ready:Shuttle.Ready Y4.env k 0:=⟨⟨cnt,neg,small⟩,head,one_bound small_zero⟩
  obtain ⟨q,read,fee⟩:=Shuttle.resolve ready apex
  let Y5:=Freeze.setReg Y4 .tj l
  have a4:passage C I σ prog pc 4 5 Y4 Y5 (q+2):=
    Shuttle.pass (op:=.compute false .tj Shuttle.physical) L ⟨by decide,rfl⟩ (Do.compute read read.fits)
  have r4:atReg Y5.env .tj l:=one_bound (show Small b l from read.fits)
  exact ⟨Y5,_,(((a0.andThen a1).andThen a2).andThen a3).andThen a4,rfl,rfl,r4,by omega⟩

def Partial (ρ:Env b) (l:Nat) :Prop:=
  atReg ρ .tj l ∧ atReg ρ .scale (1:Nat) ∧ atReg ρ .old (-1) ∧
  atReg ρ .blocks (3:Nat) ∧ atReg ρ .blk (4:Nat)

theorem constants (L:Lines b pc notifyParent prog) (prior:atReg H.env .tj l)
    (small:Small b 66) (σ:State b f) :
    ∃Y,passage C I σ prog pc 5 9 H Y 4 ∧ Y.main=H.main ∧ Y.aux=H.aux ∧
       Partial Y.env l:=by
  let Y6:=Freeze.setReg H .scale 1
  have a5:passage C I σ prog pc 5 6 H Y6 1:=
    Shuttle.pass (op:=.lit .scale 1) L ⟨by decide,rfl⟩ (Do.lit _ (show Fits b 1 from small.down (by decide:1≤66)))
  let Y7:=Freeze.setReg Y6 .old (-1)
  have a6:passage C I σ prog pc 6 7 Y6 Y7 1:=
    Shuttle.pass (op:=.lit .old (-1)) L ⟨by decide,rfl⟩ (Do.lit _ (show Fits b (-1) from small.down (by decide:1≤66)))
  let Y8:=Freeze.setReg Y7 .blocks 3
  have a7:passage C I σ prog pc 7 8 Y7 Y8 1:=
    Shuttle.pass (op:=.lit .blocks 3) L ⟨by decide,rfl⟩ (Do.lit _ (show Fits b 3 from small.down (by decide:3≤66)))
  let Y9:=Freeze.setReg Y8 .blk 4
  have a8:passage C I σ prog pc 8 9 Y8 Y9 1:=
    Shuttle.pass (op:=.lit .blk 4) L ⟨by decide,rfl⟩ (Do.lit _ (show Fits b 4 from small.down (by decide:4≤66)))
  have r5:atReg Y6.env .scale (1:Nat):=one_bound (small.down (by decide))
  have r6:atReg Y7.env .old (-1):=by
    have f:Fits b (-1):=small.down (by decide:1≤66)
    simp [Y7,Freeze.setReg,WordRAM.bind,atReg,decode f]
  have r7:atReg Y8.env .blocks (3:Nat):=one_bound (small.down (by decide))
  have r8:atReg Y9.env .blk (4:Nat):=one_bound (small.down (by decide))
  exact ⟨Y9,((a5.andThen a6).andThen a7).andThen a8,rfl,rfl,prior,r5,r6,r7,r8⟩

theorem params (L:Lines b pc notifyParent prog) (prior:Partial H.env l) (size:Small b (2*n))
    (ref2:index σ 14=k) (ref9:index σ 16=e) (ref11:index σ 15=n) :
    ∃Y,passage C I σ prog pc 9 12 H Y 9 ∧ Y.main=H.main ∧ Y.aux=H.aux ∧
       Control Y.env e l k n:=by
  let Y10:=Freeze.setReg H .outer e
  have a9:passage C I σ prog pc 9 10 H Y10 3:=
    Shuttle.grab (reg:=.outer) L ⟨by decide,rfl⟩ ref9
  let Y11:=Freeze.setReg Y10 .inner k
  have a10:passage C I σ prog pc 10 11 Y10 Y11 3:=
    Shuttle.grab (reg:=.inner) L ⟨by decide,rfl⟩ ref2
  let Y12:=Freeze.setReg Y11 .labels n
  have a11:passage C I σ prog pc 11 12 Y11 Y12 3:=
    Shuttle.grab (reg:=.labels) L ⟨by decide,rfl⟩ ref11
  have r9:atReg Y10.env .outer e:=one_bound (ref9 ▸ inside σ 16)
  have r10:atReg Y11.env .inner k:=one_bound (ref2 ▸ inside σ 14)
  have r11:atReg Y12.env .labels n:=one_bound (ref11 ▸ inside σ 15)
  obtain ⟨r4,r5,r6,r7,r8⟩:=prior
  exact ⟨Y12,(a9.andThen a10).andThen a11,rfl,rfl,r9,r4,r10,r11,r5,r6,r7,r8,size⟩

theorem kickstart (L:Lines b pc notifyParent prog) (apex:Shuttle.Apex H.main k l)
    (small:Small b 66) (size:Small b (2*n))
    (ref2:index σ 14=k) (ref9:index σ 16=e) (ref11:index σ 15=n) :
    ∃Y q,passage C I σ prog pc 0 12 H Y q ∧
      Y.main=H.main ∧ Y.aux=H.aux ∧ Control Y.env e l k n ∧ q≤109 := by
  obtain ⟨A,q,a,ma,aa,ra,hq⟩:=liftTip (σ:=σ) (I:=I) (C:=C) L apex small ref2
  obtain ⟨B,b',mb,ab,rb⟩:=constants (I:=I) (C:=C) L ra small σ
  obtain ⟨Y,c,mc,ac,rc⟩:=params (I:=I) (C:=C) L rb size ref2 ref9 ref11
  exact ⟨Y,_,(a.andThen b').andThen c,mc.trans (mb.trans ma),ac.trans (ab.trans aa),rc,by omega⟩

theorem parentBits (orig:Ready sc u z) (bank:LowBank sc (grand u) z.book buf)
    (pin:Pinned z x name top) (paid:Debit a D y E bill) (issue:Issued u x bill D E t)
    (key:t.key=some (k,δ))
    (table:Radix.Ready H.aux (axes z).length (grand u)
      (flat (matrix z buf (grand u) straight)) (grand u))
    (L:Lines b pc notifyParent prog) (atPc:σ.pc.val=pc) (space:Small b 66) (raw:2*grand u≤N)
    (ref2:index σ 14=k) (ref9:index σ 16=name (Notify.entry x k)) (ref11:index σ 15=grand u)
    (e:Intake H.main N x name) (lim:∀i∈axes x,i<N) (small:Small b N) :
    ∃Y q,Run C I prog ⟨σ,H⟩ (.step ⟨go σ (pc+13),Y⟩) q ∧
      Y.main=H.main ∧ Sensor.Change H.aux Y.aux k ∧ Triggered sc u x k Y.aux k ∧
      Radix.Ready Y.aux (axes z).length (grand u) (flat (matrix z buf (grand u) straight)) (grand u) ∧
      q≤114+60*grand u := by
  have mk:k∈x.book.cs:=by
    rcases issue.origin with ⟨rfl,_⟩|⟨l,d,rfl,_,won,_⟩
    · contradiction
    cases Option.some.inj key
    cases paid.event with
    | release _ _ _ _ _ _ _ old _ =>
      have eq:=Option.some.inj (old.selected.symm.trans won)
      rw [←eq]
      exact old.mature.1
    | _=>contradiction
  obtain ⟨A,p,run,same,aux,ctrl,fee⟩:=kickstart (C:=C) (I:=I) L
    (e.apex lim a small mk) space (small.down raw) ref2 ref9 ref11
  obtain ⟨h',start,frame,active,keep⟩:=awaken orig bank pin paid issue key table ctrl
  rw [←aux] at start
  let Y:File b:={A with aux:=h'}
  have step:passage C I σ prog pc 12 13 A Y (4+grand u*(57+3)+1):=
    Shuttle.pass (op:=.execute true Sensor.paint) L ⟨by decide,rfl⟩ (Do.execute start)
  have path:=run.andThen step
  have pos:go σ (pc+0)=σ:=(stepEq (σ:=σ) (pos:=pc) atPc rfl rfl rfl).symm
  unfold passage at path
  rw [pos] at path
  exact ⟨Y,_,path,same,frame,active,keep,by rw [Nat.mul_comm (grand u)];omega⟩

#print axioms parentBits
end Foreign.Weave
end WordAudit
