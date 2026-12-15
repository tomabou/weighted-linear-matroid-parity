import WordClockTemplateGrid
namespace WordRAM.FieldCPU
open Lean.Grind Ordinary Native ParityCode ParityPrice ForestLine.Executable
open PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open WordOrbit WordRelative WordRelative.Source
open PortController (grand)
open PortBill (physical)
open FiveBound (width)
open FiveStore (Op)
open WordOrbit.Address (advance fresh)
open RollKernel (Recipe)
set_option maxHeartbeats 2300000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {b f k top allowance renew j reads : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {weights : Ix b→ Word b} {prog : List Code}
  {S T : FiveStore.Store F} {es : List (Op F)} {name : Nat→Nat}
  {a : Recipe .rect (2*k) (4*k+1)} {tab : TensorBlocks.Table}
  {x y : Sheet F P} {D E : PortLedger.Record} {v : Ready sc u x}
  {g : Bill} {r : WordAudit.Tick F P} {m : Slip} {δ : ParityPrice.Lex P}
  {s : Machine b f} {inv : Invoice F P} {ls : List (Invoice F P)} {c : Cursor sc u}


variable {L : Layout F P b f} {tax : Nat}





open FiveIndexCost (depth)

variable {R w : Nat}



namespace Repair
open WordClockMin (task pair)
open WordAudit.Clock.Heap (Route Sound Touched Isolated Replaced fromLeaf owner words headKey item)
open WordAudit.Clock.Cap (Engine)
open WordRAM.Native.Probe (index)
open WordClockTrace (Key path repair)
open FiveScanTree (Tree pop Good model)
open FiveScan (walk earlier lookup Listed)

variable {post ret:Machine b f→Prop} {pc q start stop base len N n h d : Nat}
  {σ τ : State b f} {H : File b} {V:Store} {M:Nat→Int} {K:Nat} {dec:Coord→Option Nat}

variable {t:Bank x} {inv:Bank x→Machine b f→Prop}
  {out:Option Key→Machine b f→Prop}



open Native.Consult (Header Display Saved first second orientedCell testCell exitPC reloaded reload)
open RollCode (Tape pack)
open Native.Probe (Lines oriented)
open StencilRelink (Buffer Frame)
variable {B:Ctrl F P} {X Y:Tape F} {D₀ retPc miss gate done p i :Nat}


namespace Reseat
open StencilCode ParityMachine
open RollCode (setI)
variable {Z:Tape F} {v₁ v₂ p₀ rPtr stopPtr color:Nat}


variable {t:TensorBlocks.Table} {u₀:Nat}

open WordAudit.Clock (Cycle.Array Cycle.loc Cuts.pop)
open WordAudit.Clock
variable {names colorAt J:Nat→Nat} {xs:List Nat} {slot cut endAt win fail line arg:Nat}


variable {old:State b f}

variable {I:InputROM b f}



open Native.Alarm (Quote Ground Label ReadyClock)
open WordClockMin (role hgt o both)
open WordClockJump (active)
variable {sender:Nat} {lane side:Bool}



open WordAudit.Clock.Heap (Pins)
variable {tree:Bank x}


variable {g₀:Key}

open FiveScanFast (eventTree)
open WordAudit.Clock.Heap.Seed (Wired firstNode)
variable {pre tail:List Code} {z:Nat}

open WordAudit.Clock.Heap (mutableRoot)
variable {i' j' p' n' :Nat}
variable {s₀ s₁:FiveScanFast.Lane (task x)}

variable {v₀ v₃:Datum x} {υ:State b f}

open StencilPort (header)
variable {fuel:Nat} {H₀ H₁:File b}

namespace SeedStage
variable {r:Bool} {parent dest fromPc nextPc:Nat}
open FiveScanFast (step)

namespace Full
variable {source:Nat→Nat}

open WordAudit.Clock.Agenda (Card pointer aliasOf)
open WordAudit.Clock.Agenda.Gap (cache offset label)
open WordAudit.Clock.Agenda.Gap.Pull (ReadyAt intact)
open Native.Low32.Deck (flag)
open Pane (address)
variable {shift:Nat}

open Native.Virtual (vector prices)
open Native.Virtual.Feed (Quoted rows)
variable {A:Native.Virtual.Feed.Map} {L₀ R₀:Nat→Nat} {m r₀ w₀:Nat}

open FiveScanTree (build join)
variable {jobs₀:List (Lane x)}
namespace Preorder


open Template (Stage Pointers shielded)
open WordAudit.Foreign.Weave (Capped)
variable {u₀ v₄ donePC root nilPC lowPC highPC prevPC backPC rPC leafPC:Nat}

variable {dst d₀ g₁:Nat}

theorem Front.move (a:Front σ x source D₀ N shift base len p z)
    (next:index τ 20=p') (row:index τ 21=p'+len)
    (keep:∀i,Small b i → shielded i → (i≤26 ∨ boundary D₀ N i) → index τ i=index σ i):
    Front τ x source D₀ N shift base len p' z:=by
  have lo:=a.board.low
  have sm:=a.board.room
  have t (i:Nat) (hi:i=2 ∨ 22≤i ∧ i≤26):index τ i=index σ i:=
    keep i (sm.down (by omega)) (by unfold shielded;omega) (by omega)
  exact ⟨(t _ (by decide)).trans a.low,(t _ (by decide)).trans a.two,next,row,
    (t _ (by decide)).trans a.finish,⟨(t _ (by decide)).trans a.ptr.pos,
      (t _ (by decide)).trans a.ptr.rank,(t _ (by decide)).trans a.ptr.even⟩,
    a.board.move (fun i h=>keep i (sm.down (by unfold boundary at h;omega))
      (by unfold boundary at h;unfold shielded;omega) (Or.inr h))⟩

theorem Front.stage (a:Front σ x source D₀ N shift base len p z)
    (lo:D₀+39*N≤p) (hi:p<base+len) (packet:Template.Block (index σ) (p+len) parent dst d j):
    Stage (index σ) p (p+len) parent dst d j:=
  ⟨a.low,a.finish.symm ▸ hi,a.cell,a.row,by have:=a.board.low;omega,by omega,packet⟩

theorem prepare
    (a:Front σ x source D₀ N shift base len p z)
    (pre:Template.Prepared σ τ p (p+len) parent):
    Front τ x source D₀ N shift base len p z:=
  a.move pre.cell pre.row (fun i si f _=>pre.keep i si f)

theorem finalLeaf
    (a:Front σ x source D₀ N shift base len p z)
    (lo:D₀+39*N≤p) (_hi:p+len+5≤D₀+53*N)
    (pre:Template.Prepared σ τ p (p+len) parent)
    (w:Shield τ υ p (p+len)) :
    index υ 2=0 ∧ Pointers (index υ) (D₀+15*N) (D₀+101*N) z ∧
      index υ 32=p+5 ∧ index υ 33=p+len+5 ∧
      (∀i,Small b i → (leftOut i ∨ i=24) → (i<p ∨ p+5≤i) → (i<p+len ∨ p+len+5≤i) →
        index υ i=index σ i) ∧ υ.data=σ.data ∧ υ.out=σ.out:=by
  have small:=a.board.room
  have pos:=a.board.low
  have k (i:Nat) (h:i=2 ∨ 22≤i ∧ i≤33):index υ i=index τ i:=
    w.keep _ (small.down (by omega)) (by omega) (by omega) (by omega)
  have f:=prepare a pre
  refine ⟨(k _ (by decide)).trans f.low,⟨(k _ (by decide)).trans f.ptr.pos,
    (k _ (by decide)).trans f.ptr.rank,(k _ (by decide)).trans f.ptr.even⟩,
    (k _ (by decide)).trans pre.leftNext,(k _ (by decide)).trans pre.rightNext,?_,
    w.data.trans pre.data,w.out.trans pre.out⟩
  intro i si y l r
  unfold leftOut at y
  exact (w.keep i si (by omega) l r).trans (pre.keep i si (by unfold shielded;omega))

theorem leafClose {ω:State b f}
    (a:Front σ x source D₀ N shift base len p z)
    (lo:D₀+39*N≤p) (hi:p+len+5≤D₀+53*N)
    (k:∀i,Small b i → (leftOut i ∨ i=24) → (i<p ∨ p+5≤i) → (i<p+len ∨ p+len+5≤i) →
        index υ i=index σ i) (data:υ.data=σ.data) (out:υ.out=σ.out)
    (next:index ω 20=p+5) (row:index ω 21=p+len+5)
    (pointers:Pointers (index ω) (D₀+15*N) (D₀+101*N) (z+j))
    (keep:∀i,Small b i → Template.safe i → index ω i=index υ i)
    (data':ω.data=υ.data) (out':ω.out=υ.out):
    Saved σ ω p len 5 ∧ Front ω x source D₀ N shift base len (p+5) (z+j):=by
  have low:=a.board.low
  have m (i:Nat) (si:Small b i) (v:leftOut i ∨ i=24)
      (h:i<p ∨ p+5≤i) (g:i<p+len ∨ p+len+5≤i):index ω i=index σ i:=
    (keep _ si (by unfold leftOut at v;unfold Template.safe;omega)).trans (k i si v h g)
  have h:Saved σ ω p len 5:=⟨fun i si v=>m i si (Or.inl v),data'.trans data,out'.trans out⟩
  have t (i:Nat) (r:i=2 ∨ i=24 ∨ i=26):index ω i=index σ i:=
    m _ (a.board.room.down (by omega)) (by unfold leftOut;omega) (by omega) (by omega)
  exact ⟨h,(t _ (by decide)).trans a.low,(t _ (by decide)).trans a.two,next,by omega,
    (t _ (by decide)).trans a.finish,pointers,a.board.reuse lo hi h⟩
#print axioms leafClose
end Preorder
end Full
end SeedStage
end Reseat
end Repair
end WordRAM.FieldCPU
