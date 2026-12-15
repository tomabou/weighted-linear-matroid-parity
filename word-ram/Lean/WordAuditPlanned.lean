import WordAuditBooking
import WordAuditLive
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
open WordAudit.Foreign.Select (Resident)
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


def beginAt (tab:TensorBlocks.Table) (pc resume:Nat) :=
  emit (routeTo (header tab) false) pc ++
    (emit provision (pc+width (routeTo (header tab) false)) ++ [.ordinary (.jump resume)])

def SafeAt (tab:TensorBlocks.Table) (job:Job F P) (σ:State b f) :=
  let R:=arena tab job
  let G:=grand job.u
  let a:=cursorAt R job.N
  Vault σ (saveAt R job.N) (root G a) (firstAt G a) (nextAt G a)
    (depth (6*G)) (len G)

theorem jumpTail (L:Lines b pc [.ordinary (.jump resume)] prog) (atPc:σ.pc.val=pc) :
    WordRAM.Native.Tick C I prog ⟨σ,H⟩ (.step ⟨go σ resume,H⟩) 1 :=
  L.issue (i:=0) (op:=.jump resume) (show 0<1 by decide) atPc rfl rfl

theorem bootHere (metaEq:job.header=header tab) (placed:X.ix (header tab+1)=high job)
    (L:Lines b pc (beginAt tab pc resume) prog) (atPc:σ.pc.val=pc)
    (pre:Start prog job.u (pack ctrl X pc) n)
    (state:Shown C ctrl tab job.N (arena tab job) X σ n)
    (buf0:Buffer tab S job.N W (arena tab job) X)
    (unit:index σ 16=grand job.u)
    (sm:Small b (n+firstCost job.u)) (endAt:Small b resume) :
    ∃τ fee,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) fee ∧ fee≤firstCost job.u ∧
      τ.pc.val=resume ∧ SafeAt tab job τ ∧
      Shown C ctrl tab job.N (arena tab job) X τ (n+firstCost job.u) ∧
      (∀i,Small b i→26<i→(i<saveAt (arena tab job) job.N ∨
        cursorAt (arena tab job) job.N + 800*grand job.u ≤i)→index τ i=index σ i) := by
  obtain ⟨_,pos,_⟩:=scale_ok job
  have active:=venue metaEq placed
  have low:=active.lo
  have right:=active.highEnd
  unfold cursorAt at right
  have head:Small b (header tab+5):=sm.down (by
    have:=pre.moves.2 (header tab+5)
    have le:X.ix (header tab+5)≤n:=this
    have:=buf0.live.rptr
    omega)
  unfold beginAt at L
  obtain ⟨args,tail⟩:=Notify.segments L
  rw [span] at tail
  obtain ⟨init,jump⟩:=Notify.segments tail
  rw [span] at jump
  have firstP:firstCost job.u=addressPrice job.N+8+once (grand job.u)+1:=rfl
  obtain ⟨s,c1,start,b1,next,s10,_,_,live,off⟩:=
    wiredArgs (I:=I) (H:=H) state buf0 (by omega) false args atPc (sm.down (by omega)) head
  have src:index s 16=grand job.u:=(off _ (head.down (by have:=StencilQuiet.low tab;omega))
    (by decide) (by decide) (by decide) (by decide)).trans unit
  change index s 10=saveAt (arena tab job) job.N at s10
  obtain ⟨y,c2,build,b2,finish,ok,shown,no⟩:=
    stocked (I:=I) (H:=H) pos low s10 src init next live (sm.down (by omega))
      (Nat.le_trans pre.prog (Nat.le_add_right _ _)) active.left right
  let v:=go y resume
  have stop:WordRAM.Native.Tick C I prog ⟨y,H⟩ (.step ⟨v,H⟩) 1:=
    jumpTail jump finish
  have cap:Small b (saveAt (arena tab job) job.N+8):=by
    obtain ⟨ρ,t,_⟩:=ok.2.2.2.2
    exact t.shape.prepare.hi.down (by omega)
  refine ⟨v,_,(start.append build).append (.one stop),by omega,idx_eq endAt,
    ok.keep cap (fun _ _ _ _ _=>rfl),⟨shown.keep,shown.data,shown.out,?_⟩,?_⟩
  · intro i si
    exact Nat.le_trans (shown.low i si) (by omega)
  intro i si hi free
  exact (no i si hi free).trans (off _ si (by omega) (by omega) (by omega) (by omega))

#print axioms bootHere
end Foreign.Weave
end WordAudit
