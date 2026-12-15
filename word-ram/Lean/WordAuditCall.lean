import WordAuditPlanned
import WordAuditUnbolt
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



def atGate (tab:TensorBlocks.Table) (start pc:Nat) :=
  emit (routeTo (header tab) true) start ++ hub (start+width (routeTo (header tab) true)) pc

theorem current (hdr:job.header=header tab) (highOK:high job≤X.ix (header tab+1)) :
    Venue tab job X:=by
  have edge:=Nat.le_trans (gap job hdr) highOK
  obtain ⟨lo,pos,le⟩:=scale_ok job
  obtain ⟨bound,ht⟩:=exact_size pos
  refine ⟨?_,?_,?_,?_,?_,⟨?_,?_,?_,?_⟩⟩ <;>
    simp only [nextAt,firstAt,stopAt,root,cursorAt,saveAt,deckSlot] <;> omega

theorem request {bill:Bill} {t:WordAudit.Tick F P} {a0:Ready sc job.u x}
    (metaEq:job.header=header recipe.tab) (placed:high job≤X.ix (header recipe.tab+1))
    (track:Tracked job.u x D) (paid:Debit a0 D y E bill) (issue:Issued job.u x bill D E t)
    (mj:j∈t.children) (L:Doors b pc out prog)
    (location:Lines b start (atGate recipe.tab start pc) prog) (atPc:σ.pc.val=start)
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
    (resident:∀k δ,t.key=some (k,δ)→
      Resident sc job.u z x buf k j H name mapping c g top 3 1 ∧
      index σ 16=name (Notify.entry x k))
    (tail:∀k δ,t.key=some (k,δ)→∀ (υ : State b f) (Y : File b),
      υ.pc.val=dest out (response job.u x j k t name)→
      (∀ i,response job.u x j k t name=some i→index υ 20=i)→
      SafeAt recipe.tab job υ→
      OnHeader υ X (arena recipe.tab job) job.N→
      Shown C ctrl recipe.tab job.N (arena recipe.tab job) X υ (n+perCost job.u)→
      Driver recipe C job.u weights prog post S es bills ⟨υ,Y⟩ reads host) :
    Driver recipe C job.u weights prog post S es bills ⟨σ,H⟩ reads (perCost job.u+host) := by
  have venueOK:=current metaEq placed
  have low:=venueOK.lo
  have right:=venueOK.highEnd
  unfold cursorAt at right
  have head:Small b (header recipe.tab+5):=sm.down (by
    have le:X.ix (header recipe.tab+5)≤n:=pre.moves.2 (header recipe.tab+5)
    have:=buffer.live.rptr
    omega)
  unfold atGate at location
  obtain ⟨args,call⟩:=Notify.segments location
  rw [span] at call
  have pinVal:pinCost job.u=addressPrice job.N+8:=rfl
  obtain ⟨v,fee,path,pay,ok,v10,v25,v26,state,off⟩:=
    wiredArgs (I:=env C job.u weights) (H:=H) shown buffer (by omega) true args atPc
      (sm.down (by unfold perCost;omega)) head
  have ht:(axes x).length≤6*grand job.u:=by
    obtain ⟨_,active⟩:=track
    exact (a0.state.bounded active).2
  have scaleB:=(scale_ok job).2.2
  have below:∀i∈axes x,name i<job.N:=by
    intro i h
    exact Nat.lt_of_lt_of_le (pin.ok.lt i h) (Nat.le_trans (topOK.bound track) (by omega))
  have earlier:=venueOK.deckEnd
  have enough:Small b (saveAt (arena recipe.tab job) job.N+8):=by
    obtain ⟨ρ,t,_⟩:=park.2.2.2.2
    exact t.shape.prepare.hi.down (by omega)
  have saved:SafeAt recipe.tab job v:=by
    refine Vault.keep park enough ?_
    intro i si hi _ _
    exact off _ si (by omega) (by omega) (by omega) (by omega)
  have keep (i:Nat) (hi:i≤26) (lo:14≤i) (lt:i≤24):index v i=index σ i:=
    off i (L.low.down hi) (by omega) (by omega) (by omega) (by omega)
  have on:OnHeader v X (arena recipe.tab job) job.N:=by
    intro i lo hi
    have ge:=dir.lo
    exact (off i (dir.cap.down (by have:=dir.hi;omega)) (by omega) (by omega) (by omega) (by omega)).trans (live i lo hi)
  have pre':Start prog job.u (pack ctrl X (pc+2)) (n+(addressPrice job.N+8)):=
    ⟨⟨Nat.le_trans pre.moves.1 (by omega),fun i=>Nat.le_trans (pre.moves.2 i)
      (by omega)⟩,Nat.le_trans pre.prog (by omega),
      Nat.le_trans pre.rows (by omega),Nat.le_trans pre.pairs (by omega),
      Nat.le_trans pre.columns (by omega)⟩
  have credit:addressPrice job.N+8+15+deckCost (axes x).length+due (grand job.u) 3 1≤perCost job.u:=by
    unfold deckCost perCost
    omega
  have floor:arena recipe.tab job+16*job.N≤index v 25:=v25.symm ▸ venueOK.decks
  refine Driver.pad (Nat.le_refl reads) (show fee+(15+(deckCost (axes x).length+
    (due (grand job.u) 3 1+host)))≤perCost job.u+host by omega) (.host path
      (vaultDriver track paid issue mj L call ok finish absent pre' state buffer venueOK.field
      bank pin orig saved dir on below (by omega) floor (by omega)
      v10 v26 ((keep 24 (by decide) (by decide) (by decide)).trans count)
      (sm.down (by omega))
      ((keep 14 (by decide) (by decide) (by decide)).trans parent)
      ((keep 15 (by decide) (by decide) (by decide)).trans scale)
      (mapping:=mapping) (c:=c) ?_ ?_))
  · intro k δ key
    obtain ⟨resident',entry⟩:=resident k δ key
    exact ⟨resident',(keep 16 (by decide) (by decide) (by decide)).trans entry⟩
  intro k δ key r Y pcDone answer stable hdr result
  exact tail k δ key r Y pcDone answer stable hdr ⟨result.keep,result.data,result.out,
    fun i hi=>Nat.le_trans (result.low i hi) (by omega)⟩

#print axioms request
end Foreign.Weave
end WordAudit
