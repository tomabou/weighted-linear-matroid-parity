import WordClockFullPresent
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

open WordAudit.Clock.Agenda.Gap.Pull (prefixCode keeps protects)
open WordAudit.Foreign.Weave (Capped)
def leafImage (pc stop:Nat) (r:Bool):List Code:=
  prefixCode r pc (pc+56) ++ plantImage (pc+17) stop

structure Shield (σ τ:State b f) (p q:Nat):Prop where
  keep:∀i,Small b i→(i<4 ∨ 21<i)→(i<p ∨ p+5≤i)→(i<q ∨ q+5≤i)→index τ i=index σ i
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem shield (pre:Pinned τ υ p q) (keep:∀j,Small b j→intact j→index τ j=index σ j)
    (data:τ.data=σ.data) (out:τ.out=σ.out):Shield σ υ p q:=by
  refine ⟨fun i sm key l r=>(pre.keep _ sm (by omega) l r).trans (keep _ sm ?_),
    pre.data.trans data,pre.out.trans out⟩
  unfold intact keeps protects;omega

theorem plant
    (ok:ReadyClock sc u x)
    (mark:Mark σ x A.name D₀ (physical u.n) shift k i line r)
    (bank:Stock σ x A.name D₀ (physical u.n) i line r J)
    (book:Quoted sc u x A H₀ dec m r₀ w₀ K shift (physical u.n) V M L₀ R₀)
    (size:Span b (seedHeap x) base len) (hp:base≤p ∧ p+5≤base+len)
    (front:base+2*len≤D₀+53*physical u.n)
    (pcell:index σ 20=p) (prow:index σ 21=p+len) (back:index σ 12=parent)
    (zero:index σ 2=0)
    (atP:At pc (leafImage pc stop r) prog)
    (cap:Small b (pc+67)) (exit:Small b stop) (here:σ.pc.val=pc)
    (bound:Capped (index σ) n) (sm:Small b (n+16)):
    ∃τ j,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) j ∧ j≤54 ∧ τ.pc.val=stop ∧ Shield σ τ p (p+len) ∧
      Heap.Seed.Wired sc u x dec (rows shift (physical u.n)) (vector V L₀ R₀) (prices M L₀ R₀)
        (pair sc x) τ (.leaf (step (task x) (sourceLane x i r))) p parent 0 ∧
      ((step (task x) (sourceLane x i r)).isSome→Nonempty
        (Pad A.name sc u x dec (rows shift (physical u.n)) (vector V L₀ R₀) (prices M L₀ R₀)
          D₀ base len τ p i r)):=by
  have l:=size.lo
  have h:=size.cap
  have slots:Small b 26:=h.down (by omega)
  unfold leafImage at atP
  have len₀:(prefixCode r pc (pc+56)).length=17:=by cases r<;>rfl
  obtain ⟨fetch,start⟩:=atP.split len₀
  have code:=plantCode start cap exit
  obtain ⟨v,t,ev,fee,pos,active,same,data,out⟩:=WordAudit.Clock.Agenda.Gap.Pull.run
    (C:=C) (I:=I) (H:=H) (fetch.lines len₀ (cap.down (by omega))) here (cap.down (by omega))
    mark.live bound sm slots
  have v0:index v 2=0:=(same _ (slots.down (by decide))
    (by unfold intact keeps protects;decide)).trans zero
  by_cases plus:role x i=.plus
  · have yes:2<flag x.line i:=(high _ _).mpr plus
    rw [ite_eq_right (by omega)] at pos
    obtain ⟨setup,gap⟩:=mark.present ok plus bank book size hp front pcell prow back same (active yes)
    obtain ⟨τ,j,g,m,pc',pre,wired,valid⟩:=setup.emit (C:=C) (I:=I) (H:=H) ok plus code pos v0 gap
    exact ⟨τ,_,ev.append g,by omega,pc',shield pre same data out,wired,valid⟩
  have no:flag x.line i≤2:=Nat.le_of_not_lt (mt (high _ _).mp plus)
  rw [ite_eq_left no] at pos
  have v20:index v 20=p:=(same _ (slots.down (by decide))
    (by unfold intact keeps protects;decide)).trans pcell
  have v12:index v 12=parent:=(same _ (slots.down (by decide))
    (by unfold intact keeps protects;decide)).trans back
  obtain ⟨τ,ev',endAt,pr,cert⟩:=empty (C:=C) (I:=I) (H:=H) (q:=p+len) (x:=x) (u:=u)
    (sc:=sc) (dec:=dec) (N:=rows shift (physical u.n)) (V:=vector V L₀ R₀) (M:=prices M L₀ R₀)
    code.no pos v20 v12 v0 (by omega) (h.down (by omega)) exit
  rw [inactive plus]
  exact ⟨τ,_,ev.append ev',by omega,endAt,shield pr same data out,cert,by simp⟩

#print axioms plant
end Full
end SeedStage
end Reseat
end Repair
end WordRAM.FieldCPU
