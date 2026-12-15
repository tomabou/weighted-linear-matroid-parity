import WordAuditTrip
namespace WordAudit
open Lean.Grind ParityCode ParityPrice ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortController (grand)
open PortLedger (Record)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 700000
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






variable {popAt:Nat}


def listFee (N:Nat) := 192+308*N
def itemFee (job:Job F P):=Nest.fee job.N+tariff job
def queueCost (job:Job F P) (cnt:Nat):=listFee job.N+cnt*itemFee job

theorem enumerate {a0:Ready sc job.u x}
    (L:Lines b src (Nest.queue (header recipe.tab)) prog)
    (w:Wiring recipe b prog out pc start pos (src+5) done)
    (c:Setup recipe.tab job b X S B W sc z x buf name D top)
    (track:Tracked job.u x D) (paid:Debit a0 D y E bill)
    (issue:Issued job.u x bill D E t) (key:t.key=some (k,δ))
    (pre:Start prog job.u (pack ctrl X (pc+2)) n) (atPc:σ.pc.val=src)
    (e:Campus job C ctrl recipe.tab X z buf k n σ H) (s:Surface H.main job.N x name)
    (room:Small b (n+t.children.length*gained job+1))
    (tail:∀ (υ:State b f) (Y:File b),υ.pc.val=done→
      Campus job C ctrl recipe.tab X z buf k (n+t.children.length*gained job) υ Y→
      Archive σ υ (arena recipe.tab job) job.N→
      Nest.Kept H.main Y.main→Surface Y.main job.N x name→
      (∀j∈t.children,WordRAM.get Y.main .gram 8 22 j=Nest.encode (response job.u x j k t name))→
      Driver recipe C job.u weights prog post S es bills ⟨υ,Y⟩ reads host) :
    Driver recipe C job.u weights prog post S es bills ⟨σ,H⟩ reads
      (queueCost job t.children.length+host):=by
  have span:=(c.space pre (room.down (by omega))).1
  have place:arena recipe.tab job=header recipe.tab+8+3*job.N:=rfl
  have head:Small b (header recipe.tab):=span.down (by omega)
  have size:index σ (header recipe.tab)=job.N:=(e.shown.keep _ head (by
    unfold WordRAM.FieldCPU.Arena.pinned;omega)).trans c.buffer.live.dim
  obtain ⟨Y,q,path,frame,aux,stack,ledger,keys,blocks,gates,fee⟩:=
    listNative (C:=C) (I:=env C job.u weights) L atPc w.space size e.parent
      s.ledger c.lim s.keys s.blocks s.gates paid issue key
  have len:(axes x).length≤6*grand job.u:=by
    obtain ⟨_,act⟩:=track
    exact (a0.state.bounded act).2
  have eq:(axes x).length=2*(grand job.u+x.book.cs.length):=
    RoundState.countAxes a0.state.mounted.st a0.state.even
  have scale:=(scale_ok job).2.2
  have price:q+(t.children.length*tariff job+(75+host))≤queueCost job t.children.length+host:=by
    unfold queueCost listFee itemFee
    rw [Nat.mul_add]
    unfold Nest.budget at fee
    omega
  refine Driver.pad (Nat.le_refl reads) price (.host path
    (trip w c track paid issue key (List.Subset.refl _) pre (idx_eq L.cap)
      (e.going _ aux) ⟨ledger,keys,blocks,gates⟩ stack room ?_))
  intro υ Z atEnd campus ark reply
  have keep:=frame.trans reply.toKept
  exact tail _ _ atEnd campus (fun _ si lo hi mid=>ark _ si lo hi mid) keep
    (s.keep a0 c.lim keep w.space) reply.now

#print axioms enumerate
end Foreign.Weave
end WordAudit
