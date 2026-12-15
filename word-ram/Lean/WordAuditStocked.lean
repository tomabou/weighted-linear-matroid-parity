import WordAuditStashRead
import WordAuditCaller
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





def stockedCost (u:Input F P) (N:Nat) := WidthScan.rate N + launchedCost u N
theorem runStocked {bill:Bill} {t:WordAudit.Tick F P} {a0:Ready sc job.u x}
    (metaEq:job.header=header recipe.tab) (placed:high job≤X.ix (header recipe.tab+1))
    (track:Tracked job.u x D) (paid:Debit a0 D y E bill) (issue:Issued job.u x bill D E t)
    (mj:j∈t.children) (L:Doors b pc out prog)
    (location:Lines b start (driveAt recipe.tab start pc) prog)
    (first:Lines b pos (announce pos start) prog)
    (base:Lines b src (emit (WidthScan.stash (header recipe.tab)) src) prog)
    (endAt:pos=src+width (WidthScan.stash (header recipe.tab))) (atPc:σ.pc.val=src)
    (finish:Small b out.found) (absent:Small b out.absent)
    (pre:Start prog job.u (pack ctrl X (pc+2)) n)
    (shown:Shown C ctrl recipe.tab job.N (arena recipe.tab job) X σ n)
    (buffer:Buffer recipe.tab S job.N W (arena recipe.tab job) X)
    (bank:LowBank sc (grand job.u) z.book buf) (pin:Pinned z x name top)
    (orig:Ready sc job.u z) (topOK:WordOrbit.Address.Room job.u D top)
    (park:SafeAt recipe.tab job σ)
    (dir:Pane.Directory b B (arena recipe.tab job) job.N X x.line name)
    (live:OnHeader σ X (arena recipe.tab job) job.N)
    (known:index σ (arena recipe.tab job+63*job.N)=job.u.g)
    (dims:index σ (arena recipe.tab job+63*job.N+1)=ParityPriceDigits.count job.u)
    (sm:Small b (n+WidthScan.rate job.N+perCost job.u))
    (child:index σ 17=j)
    (labels:Small b (axes z).length)
    (table:Radix.Ready H.aux (axes z).length (grand job.u)
      (flat (matrix z buf (grand job.u) straight)) (grand job.u))
    (ledger:Intake H.main job.N x name) (lim:∀i∈axes x,i<job.N)
    (blocks:∀i∈axes x,WordRAM.get H.main .gram 8 0 i=x.line.desk.s.g.block i+1)
    (gates:GateIndex H.main x) (winner:∀k δ,t.key=some (k,δ)→index σ 14=k)
    (tail:∀k δ,t.key=some (k,δ)→∀ (υ : State b f) (Y : File b),
      Y.main=H.main→
      Radix.Ready Y.aux (axes z).length (grand job.u)
        (flat (matrix z buf (grand job.u) straight)) (grand job.u)→
      Stamps sc job.u x k j Y.aux name j k→
      υ.pc.val=dest out (response job.u x j k t name)→
      (∀ i,response job.u x j k t name=some i→index υ 20=i)→
      Shelf (set (set σ 15 (grand job.u)) 16 (name (Notify.entry x k))) υ (arena recipe.tab job) job.N→
      SafeAt recipe.tab job υ→
      OnHeader υ X (arena recipe.tab job) job.N→
      Shown C ctrl recipe.tab job.N (arena recipe.tab job) X υ (n+WidthScan.rate job.N+perCost job.u)→
      Driver recipe C job.u weights prog post S es bills ⟨υ,Y⟩ reads host) :
    Driver recipe C job.u weights prog post S es bills ⟨σ,H⟩ reads (stockedCost job.u job.N+host) := by
  obtain ⟨low,_,rb⟩:=scale_ok job
  have head:Small b (header recipe.tab+5):=sm.down (by
    have le:X.ix (header recipe.tab+5)≤n:=pre.moves.2 (header recipe.tab+5)
    have:=buffer.live.rptr
    omega)
  have space:Small b 26:=head.down (by have:=StencilQuiet.low recipe.tab;omega)
  obtain ⟨τ,cost,path,fee,after,count,scale,room,state,on,keep⟩:=
    WidthScan.measured (I:=env C job.u weights) (H:=H) a0 (by unfold Job.N;have:=job.m;omega)
      job.even known dims pin (Nat.le_trans (topOK.bound track) (by omega)) dir live shown buffer
      (by have:=gap job metaEq;omega) base atPc (sm.down (by omega)) head
  have fit:SafeAt recipe.tab job τ:=by
    have lo:=(current metaEq placed).lo
    refine Vault.keep park ?_ ?_
    · obtain ⟨ρ,t,_⟩:=park.2.2.2.2
      exact t.shape.prepare.hi.down (by omega)
    exact fun i si hi _ _=>keep _ si (by unfold WidthScan.saved WidthScan.quiet;omega)
  have pre':Start prog job.u (pack ctrl X (pc+2)) (n+WidthScan.rate job.N):=
    ⟨⟨Nat.le_trans pre.moves.1 (by omega),fun i=>Nat.le_trans (pre.moves.2 i)
      (by omega)⟩,Nat.le_trans pre.prog (by omega),Nat.le_trans pre.rows (by omega),
      Nat.le_trans pre.pairs (by omega),Nat.le_trans pre.columns (by omega)⟩
  have price:cost+(launchedCost job.u job.N+host)≤stockedCost job.u job.N+host:=
    by unfold stockedCost;omega
  refine Driver.pad (Nat.le_refl reads) price (.host path
    (callNative metaEq placed track paid issue mj L location first (after.trans endAt.symm)
    finish absent pre' state buffer bank pin orig topOK fit dir on count sm scale
    ((keep _ (space.down (by decide)) (by unfold WidthScan.saved WidthScan.quiet;decide)).trans child)
    room labels table ledger lim blocks gates ?_ ?_))
  · intro k δ key
    exact (keep 14 (space.down (by decide)) (by unfold WidthScan.saved WidthScan.quiet;decide)).trans
      (winner k δ key)
  intro k δ key υ Y main rank stamps dest answer conserved
  refine tail k δ key υ Y main rank stamps dest answer ?_
  intro i si lo hi mid
  refine (conserved i si lo hi mid).trans ?_
  by_cases eq:i=16
  · subst i
    have s:Small b (name (Notify.entry x k)):=sm.down (by
      have:=pin.ok.lt _ (live_at paid issue mj key).2
      have:=topOK.bound track
      unfold perCost;omega)
    rw [Probe.set_ok s,Probe.set_ok s]
  rw [Probe.set_index si (space.down (by decide)) eq,Probe.set_index si (space.down (by decide)) eq]
  by_cases eq₁:i=15
  · subst i
    rw [Probe.set_ok (sm.down (by unfold perCost;omega))]
    exact scale
  rw [Probe.set_index si (space.down (by decide)) eq₁]
  exact keep i si (by unfold WidthScan.saved WidthScan.quiet;omega)

#print axioms runStocked
end Foreign.Weave
end WordAudit
