import WordAuditSurvive
import WordAuditFolio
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
open WordRAM.FieldCPU.Gauss (arena high)
open StencilPort (header)
open PortChart (Job)
variable {R B A resume:Nat} {job:Job F P} {tab:TensorBlocks.Table}





def stagedAt (tab:TensorBlocks.Table) (start pc:Nat) := salute ++ atGate tab (start+7) pc

theorem requestStamped {bill:Bill} {t:WordAudit.Tick F P} {a0:Ready sc job.u x}
    (metaEq:job.header=header recipe.tab) (placed:high job≤X.ix (header recipe.tab+1))
    (track:Tracked job.u x D) (paid:Debit a0 D y E bill) (issue:Issued job.u x bill D E t)
    (mj:j∈t.children) (L:Doors b pc out prog)
    (location:Lines b start (stagedAt recipe.tab start pc) prog) (atPc:σ.pc.val=start)
    (finish:Small b out.found) (absent:Small b out.absent)
    (pre:Start prog job.u (pack ctrl X (pc+2)) n)
    (shown:Shown C ctrl recipe.tab job.N (arena recipe.tab job) X σ n)
    (buffer:Buffer recipe.tab S job.N W (arena recipe.tab job) X)
    (bank:LowBank sc (grand job.u) z.book buf) (pin:Pinned z x name top)
    (orig:Ready sc job.u z) (topOK:WordOrbit.Address.Room job.u D top)
    (park:SafeAt recipe.tab job σ)
    (dir:Pane.Directory b B (arena recipe.tab job) job.N X x.line name)
    (live:OnHeader σ X (arena recipe.tab job) job.N)
    (count:index σ 24=(axes x).length)
    (sm:Small b (n+perCost job.u))
    (parent:index σ 14=g) (scale:index σ 15=grand job.u)
    (child:index σ 17=c)
    (labels:Small b (axes z).length)
    (table:Radix.Ready H.aux (axes z).length (grand job.u)
      (flat (matrix z buf (grand job.u) straight)) (grand job.u))
    (records:∀k δ,t.key=some (k,δ)→
      Stamps sc job.u x k j H.aux name c g ∧
      index σ 16=name (Notify.entry x k))
    (tail:∀k δ,t.key=some (k,δ)→∀ (υ : State b f) (Y : File b),Watch.kept (armed H c) Y→
      Y.main=H.main→Keep H.aux Y.aux→
      Radix.Ready Y.aux (axes z).length (grand job.u)
        (flat (matrix z buf (grand job.u) straight)) (grand job.u)→
      Stamps sc job.u x k j Y.aux name c g→
      υ.pc.val=dest out (response job.u x j k t name)→
      (∀ i,response job.u x j k t name=some i→index υ 20=i)→
      SafeAt recipe.tab job υ→
      OnHeader υ X (arena recipe.tab job) job.N→
      Shown C ctrl recipe.tab job.N (arena recipe.tab job) X υ (n+perCost job.u)→
      Driver recipe C job.u weights prog post S es bills ⟨υ,Y⟩ reads host) :
    Driver recipe C job.u weights prog post S es bills ⟨σ,H⟩ reads (9+(perCost job.u+host)) := by
  unfold stagedAt at location
  obtain ⟨prefixCode,body⟩:=Notify.segments location
  have limit:Small b 17:=L.low.down (by decide)
  obtain ⟨startUp,regs,dims⟩:=welcome (C:=C) (I:=env C job.u weights) (H:=H) prefixCode atPc limit child
  have enough:Small b (18*grand job.u):=sm.down (by unfold perCost;omega)
  have alloc:Small b top:=enough.down (topOK.bound track)
  have raw:Small b (2*grand job.u):=enough.down (by omega)
  have cn:Small b c:=child ▸ inside σ 17
  have pos:(go σ (start+7)).pc.val=start+7:=idx_eq prefixCode.cap
  refine Driver.host startUp (requestSafe (mapping:=straight) (c:=c) metaEq placed track paid
    issue mj L body pos finish absent pre ⟨shown.keep,shown.data,shown.out,shown.low⟩ buffer bank pin orig topOK park dir live
    count sm parent scale ?_ ?_)
  · intro k δ key
    obtain ⟨h,entry⟩:=records k δ key
    exact ⟨h.read pin paid issue mj key limit alloc raw labels cn table regs dims rfl,entry⟩
  intro k δ key υ Y file
  have e:Keep H.aux Y.aux:=file.bank
  exact tail k δ key υ Y file file.1 e (e.table (limit.down (by decide)) table)
    ((records k δ key).1.keep (limit.down (by decide)) e)

#print axioms requestStamped
end Foreign.Weave
end WordAudit
