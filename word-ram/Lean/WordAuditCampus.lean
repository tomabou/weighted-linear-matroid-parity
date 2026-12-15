import WordAuditStocked
import WordAuditListNative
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






structure Surface (h:Mem b) (N:Nat) (x:Sheet F P) (name:Nat→Nat) : Prop where
  ledger:Intake h N x name
  keys:Held h x.book.cs
  blocks:∀i∈axes x,WordRAM.get h .gram 8 0 i=x.line.desk.s.g.block i+1
  gates:GateIndex h x

theorem Surface.keep (e:Surface h N x name) (a:Ready sc u x) (lim:∀i∈axes x,i<N)
    (frame:Nest.Kept h mem) (sm:Small b 66):Surface mem N x name:=by
  have tabs:=e.ledger.tabs a lim e.keys
  refine ⟨e.ledger.persistent tabs sm frame,⟨(tabs.transport sm frame).count,?_⟩,?_,?_⟩
  · intro i lt
    exact (frame.block 14 (sm.down (by decide)) 2 (sm.down (by decide)) (.inl (by decide)) _).trans
      (e.keys.2 i lt)
  · intro i mi
    exact (frame.block 8 (sm.down (by decide)) 0 small_zero (by unfold Nest.safe;decide) _).trans
      (e.blocks i mi)
  intro d plus
  exact (frame.block 8 (sm.down (by decide)) 19 (sm.down (by decide)) (by unfold Nest.safe;decide) _).trans
    (e.gates d plus)

def Archive (σ υ:State b f) (ptr N:Nat) : Prop :=
  ∀i,Small b i→(i=14 ∨ 26<i)→i<ptr+64*N→(i<ptr+60*N ∨ ptr+61*N≤i)→index υ i=index σ i

variable {υ:State b f}
theorem Archive.id:Archive σ σ ptr N:=fun _ _ _ _ _=>rfl
theorem Archive.trans (g:Archive σ τ ptr N) (e:Archive τ υ ptr N):Archive σ υ ptr N:=
  fun _ s l h d=>(e _ s l h d).trans (g _ s l h d)

theorem Archive.restore (g:Shelf (set (set σ 15 n) 16 j) υ ptr N) (sm:Small b 66):
    Archive σ υ ptr N:=by
  intro i si lo hi mid
  rw [g i si (by omega) hi mid,Probe.set_index si (sm.down (by decide)) (by omega),
    Probe.set_index si (sm.down (by decide)) (by omega)]

structure Campus (job:Job F P) (C:Codec F f) (ctrl:Ctrl F P) (tab:TensorBlocks.Table)
    (X:Tape F) (z:Sheet F P) (buf:Nat→Nat→Int) (k n:Nat) (σ:State b f) (H:File b) : Prop where
  shown:Shown C ctrl tab job.N (arena tab job) X σ n
  park:SafeAt tab job σ
  live:OnHeader σ X (arena tab job) job.N
  known:index σ (arena tab job+63*job.N)=job.u.g
  dims:index σ (arena tab job+63*job.N+1)=ParityPriceDigits.count job.u
  parent:index σ 14=k
  table:Radix.Ready H.aux (axes z).length (grand job.u)
      (flat (matrix z buf (grand job.u) straight)) (grand job.u)

theorem Campus.going (e:Campus job C ctrl tab X z buf k n σ H) (pc:Nat) (aux:Y.aux=H.aux):
    Campus job C ctrl tab X z buf k n (go σ pc) Y:=by
  refine ⟨⟨e.shown.keep,e.shown.data,e.shown.out,e.shown.low⟩,?_,e.live,e.known,e.dims,e.parent,
    aux.symm ▸ e.table⟩
  obtain ⟨p,q,r,s,t,u,v,w⟩:=e.park
  exact ⟨p,q,r,s,t,u,v,w⟩

theorem Campus.regain (e:Campus job C ctrl tab X z buf k n σ H)
    (ark:Archive σ τ (arena tab job) job.N)
    (shown:Shown C ctrl tab job.N (arena tab job) X τ m)
    (park:SafeAt tab job τ) (live:OnHeader τ X (arena tab job) job.N)
    (table:Radix.Ready Y.aux (axes z).length (grand job.u)
      (flat (matrix z buf (grand job.u) straight)) (grand job.u))
    (span:Small b (arena tab job+64*job.N)) :
    Campus job C ctrl tab X z buf k m τ Y:=by
  have low:=(scale_ok job).1
  exact ⟨shown,park,live,(ark _ (span.down (by omega)) (by omega) (by omega) (by omega)).trans e.known,
    (ark _ (span.down (by omega)) (by omega) (by omega) (by omega)).trans e.dims,
    (ark _ (span.down (by omega)) (by omega) (by omega) (by omega)).trans e.parent,table⟩

#print axioms Campus.regain
end Foreign.Weave
end WordAudit
