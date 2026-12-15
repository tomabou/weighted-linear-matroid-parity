



import WordAuditCarried
import WordAuditSwitching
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




def announce (pos dst:Nat) := Switch.preface pos ++ [.ordinary (.jump dst)]
def launchedCost (u:Input F P) (N:Nat) := 178+13*N+fullCost u N
theorem callNative {bill:Bill} {t:WordAudit.Tick F P} {a0:Ready sc job.u x}
    (metaEq:job.header=header recipe.tab) (placed:high job≤X.ix (header recipe.tab+1))
    (track:Tracked job.u x D) (paid:Debit a0 D y E bill) (issue:Issued job.u x bill D E t)
    (mj:j∈t.children) (L:Doors b pc out prog)
    (location:Lines b start (driveAt recipe.tab start pc) prog)
    (first:Lines b pos (announce pos start) prog) (atPc:σ.pc.val=pos)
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
    (scale:index σ 15=grand job.u)
    (child:index σ 17=j) (room:index σ 19=job.N)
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
      Shelf (set σ 16 (name (Notify.entry x k))) υ (arena recipe.tab job) job.N→
      SafeAt recipe.tab job υ→
      OnHeader υ X (arena recipe.tab job) job.N→
      Shown C ctrl recipe.tab job.N (arena recipe.tab job) X υ (n+perCost job.u)→
      Driver recipe C job.u weights prog post S es bills ⟨υ,Y⟩ reads host) :
    Driver recipe C job.u weights prog post S es bills ⟨σ,H⟩ reads (launchedCost job.u job.N+host) := by
  have key:∃k δ,t.key=some (k,δ):=by
    rcases issue.origin with ⟨rfl,_⟩|⟨k,δ,rfl,_⟩
    · exact False.elim (List.not_mem_nil mj)
    exact ⟨k,δ,rfl⟩
  obtain ⟨k,δ,key⟩:=key
  have space:Small b 66:=sm.down (by unfold perCost pinCost addressPrice;omega)
  have small:Small b job.N:=room ▸ inside σ 19
  have evidence:=switching ledger lim small blocks gates paid issue mj key
  have ll:=pin.ok.lt _ (live_at paid issue mj key).2
  have bound:name (Notify.entry x k)<job.N:=Nat.lt_of_lt_of_le ll (Nat.le_trans (topOK.bound track)
    (by have:=(scale_ok job).2.2;omega))
  unfold announce at first
  obtain ⟨fetch,hop⟩:=Notify.segments first
  obtain ⟨τ,V,p,run,after,frame,answer,main,aux,fee⟩:=Switch.load (C:=C)
    (I:=env C job.u weights) fetch (winner k δ key) space evidence atPc
  have goLast:=jumpTail (C:=C) (I:=env C job.u weights) (H:=V) hop after
  let r:=go τ start
  have pos':r.pc.val=start:=idx_eq (location.cap.down (Nat.le_add_right _ _))
  have carry (i:Nat) (hi:i≤66) (ne:i≠16):index r i=index σ i:=
    frame.untouched _ (space.down hi) ne
  have next:Shown C ctrl recipe.tab job.N (arena recipe.tab job) X r n:=by
    refine ⟨?_,frame.data.trans shown.data,frame.out.trans shown.out,?_⟩
    · intro i si pin
      have low:=StencilQuiet.low recipe.tab
      have last:=(current metaEq placed).highEnd
      unfold cursorAt at last
      have lo:=(current metaEq placed).lo
      exact (frame.untouched i si (by unfold WordRAM.FieldCPU.Arena.pinned at pin;omega)).trans
        (shown.keep i si pin)
    intro i si
    by_cases eq:i=16
    · subst i
      have:=shown.low 19 (space.down (by decide))
      change index τ 16≤n
      omega
    exact Nat.le_trans (Nat.le_of_eq (frame.untouched i si eq)) (shown.low i si)
  have state:SafeAt recipe.tab job r:=by
    have lo:=(current metaEq placed).lo
    refine Vault.keep park ?_ ?_
    · obtain ⟨ρ,t,_⟩:=park.2.2.2.2
      exact t.shape.prepare.hi.down (by omega)
    exact fun i si hi _ _=>frame.untouched _ si (by omega)
  have hdr:OnHeader r X (arena recipe.tab job) job.N:=by
    intro i lo hi
    have ge:=dir.lo
    exact (frame.untouched i (dir.cap.down (by have:=dir.hi;omega)) (by omega)).trans (live _ lo hi)
  have total:p+1+(fullCost job.u job.N+host)≤launchedCost job.u job.N+host:=by unfold launchedCost;omega
  refine Driver.pad (Nat.le_refl reads) total (.host (run.append (.one goLast))
    (carryNative metaEq placed track paid issue mj L location pos' finish absent pre next buffer bank
      pin orig topOK state dir hdr ((carry _ (by decide) (by decide)).trans count) sm
      ((carry _ (by decide) (by decide)).trans scale) ((carry _ (by decide) (by decide)).trans child)
      ((carry _ (by decide) (by decide)).trans room) labels (aux.symm ▸ table)
      (main.symm ▸ ledger) lim ?_ ?_))
  · intro l d h
    have eq:=congrArg Prod.fst (Option.some.inj (h.symm.trans key))
    simp only at eq
    rw [eq]
    exact ⟨(carry 14 (by decide) (by decide)).trans (winner _ _ key),answer⟩
  intro l d h υ Y ma rank data pos ok shelf
  refine tail l d h υ Y (ma.trans main) rank data pos ok ?_
  intro i si lo hi mid
  refine (shelf i si lo hi mid).trans ?_
  by_cases eq:i=16
  · subst i
    have eq:=congrArg Prod.fst (Option.some.inj (h.symm.trans key))
    simp only at eq
    rw [eq,Probe.set_ok (small.down (Nat.le_of_lt bound))]
    exact answer
  exact (frame.untouched _ si eq).trans (Probe.set_index si (space.down (by decide)) eq).symm

#print axioms callNative
end Foreign.Weave
end WordAudit
