



import WordAuditOracle
import WordAuditStamped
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




def driveAt (tab:TensorBlocks.Table) (start pc:Nat) :=
  notifyParent ++ (Shuttle.full (start+13) ++ stagedAt tab (start+38) pc)

def fullCost (u:Input F P) (N:Nat) :=
  114+60*grand u+Shuttle.fee N (grand u)+9+perCost u

theorem requestNative {bill:Bill} {t:WordAudit.Tick F P} {a0:Ready sc job.u x}
    (metaEq:job.header=header recipe.tab) (placed:high job≤X.ix (header recipe.tab+1))
    (track:Tracked job.u x D) (paid:Debit a0 D y E bill) (issue:Issued job.u x bill D E t)
    (mj:j∈t.children) (L:Doors b pc out prog)
    (location:Lines b start (driveAt recipe.tab start pc) prog) (atPc:σ.pc.val=start)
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
    (pointers:∀k δ,t.key=some (k,δ)→index σ 14=k ∧ index σ 16=name (Notify.entry x k))
    (tail:∀k δ,t.key=some (k,δ)→∀ (υ : State b f) (Y : File b),
      Y.main=H.main→
      Radix.Ready Y.aux (axes z).length (grand job.u)
        (flat (matrix z buf (grand job.u) straight)) (grand job.u)→
      Stamps sc job.u x k j Y.aux name j k→
      υ.pc.val=dest out (response job.u x j k t name)→
      (∀ i,response job.u x j k t name=some i→index υ 20=i)→
      SafeAt recipe.tab job υ→
      OnHeader υ X (arena recipe.tab job) job.N→
      Shown C ctrl recipe.tab job.N (arena recipe.tab job) X υ (n+perCost job.u)→
      Driver recipe C job.u weights prog post S es bills ⟨υ,Y⟩ reads host) :
    Driver recipe C job.u weights prog post S es bills ⟨σ,H⟩ reads (fullCost job.u job.N+host) := by
  have key:∃k δ,t.key=some (k,δ):=by
    rcases issue.origin with ⟨rfl,_⟩|⟨k,δ,rfl,_⟩
    · exact False.elim (List.not_mem_nil mj)
    exact ⟨k,δ,rfl⟩
  obtain ⟨k,δ,key⟩:=key
  obtain ⟨ref2,ref9⟩:=pointers k δ key
  have raw:2*grand job.u≤job.N:=by have:=(scale_ok job).2.2;omega
  have space:Small b 66:=sm.down (by unfold perCost pinCost addressPrice;omega)
  have small:Small b job.N:=room ▸ inside σ 19
  have alloc:Small b top:=small.down (Nat.le_trans (topOK.bound track) (by have:=(scale_ok job).2.2;omega))
  unfold driveAt at location
  obtain ⟨mask,front⟩:=Notify.segments location
  obtain ⟨scan,anchorBlock⟩:=Notify.segments front
  obtain ⟨A,p,one,ma,_,trig,sorted,pay⟩:=parentBits (C:=C) (I:=env C job.u weights)
    orig bank pin paid issue key table mask atPc space raw ref2 ref9 scale ledger lim small
  have cap:Small b (start+13):=mask.cap
  have pos:(go σ (start+13)).pc.val=start+13:=idx_eq cap
  have data:Intake A.main job.N x name:=ma.symm ▸ ledger
  obtain ⟨B,q,two,mb,marks,price,stable,fee⟩:=applyNow (C:=C) (I:=env C job.u weights)
    data lim pin alloc raw paid issue mj sorted scan pos space child room scale
  have state:Stamps sc job.u x k j B.aux name j k:=marks.triggered (space.down (by decide))
    (by intro _ _ _ _ ne;exact False.elim (ne rfl)) (stable k k trig)
  have pc':(go (go σ (start+13)) (start+13+25)).pc.val=start+38:=idx_eq scan.cap
  have total:p+q+(9+(perCost job.u+host))≤fullCost job.u job.N+host:=by unfold fullCost;omega
  refine Driver.pad (Nat.le_refl reads) total (.host (one.append two) 
    (requestStamped (g:=k) (c:=j) metaEq placed track paid issue mj L anchorBlock pc' finish absent pre
      ⟨shown.keep,shown.data,shown.out,shown.low⟩ buffer bank pin orig topOK park dir live count sm
      ref2 scale child labels price ?_ ?_))
  · intro j' δ' key'
    have eq:=congrArg Prod.fst (Option.some.inj (key'.symm.trans key))
    simp only at eq
    rw [eq]
    exact ⟨state,ref9⟩
  intro k' δ' key' υ Y _ main _ ready seen
  have eq:=congrArg Prod.fst (Option.some.inj (key'.symm.trans key))
  simp only at eq
  subst k'
  exact tail k δ' key' υ Y (main.trans (mb.trans ma)) ready seen

#print axioms requestNative
end Foreign.Weave
end WordAudit
