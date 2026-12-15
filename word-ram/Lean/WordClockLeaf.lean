
import WordClockDials
import WordClockCursor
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


theorem replacedPoint {tree:Bank x}
    {s:FiveScanFast.Lane (task x)}
    (atLeaf:p=owner (pair sc x) tree base)
    (selected:item (pair sc x) tree=some ((sender,i),s))
    (stored:X.ix p=p+1)
    (ancestor:X.ix (p+3)=fromLeaf (pair sc x) tree base 0)
    (big:27≤p) (fit:Small b (p+5)) (far:p+5≤q)
    (v:Follows x s sender xs colorAt arg cut slot)
    (g:WordClockJump.Good xs colorAt J) (lim:cut≤xs.length)
    (labels:Dials sc u x dec N V M X p sender names xs)
    (h:Moved C B X t len D₀ n base p q τ)
    (land:Landed X τ p q line names (Cuts.pop xs colorAt J arg cut slot)) :
    Replaced sc u x dec N V M (pair sc x) (FiveScanFast.step (task x)) τ tree base 0:=by
  have parent:index τ (p+3)=fromLeaf (pair sc x) tree base 0:=
    (h.high _ (by omega) (fit.down (by omega)) (by omega) (by omega)
      (by omega) (by omega)).trans ancestor
  have keep:index τ (p+1)=X.ix (p+1):=
    h.high _ (by omega) (fit.down (by omega)) (by omega) (by omega) (by omega) (by omega)
  unfold Replaced Heap.replace
  rw [←atLeaf,selected,Option.bind_some]
  dsimp only
  have result:=follows v g lim
  cases eid:Cuts.pop xs colorAt J arg cut slot with
  | none=>
    rw [eid] at result land
    change FiveScanFast.step (task x) s=none at result
    rw [result]
    exact ⟨⟨by omega,fit,land,by simp⟩,parent,by simp⟩
  | some z=>
    obtain ⟨j,k⟩:=z
    rw [eid] at result land
    obtain ⟨s',next,_⟩:=result
    rw [next]
    obtain ⟨val,storedJ,_,_⟩:=land
    obtain ⟨_,mem⟩:=(boundPop eid).resolve_right (Nat.not_lt_of_ge lim)
    obtain ⟨l,r,quote,left,right⟩:=labels _ mem
    have row:=val.trans stored
    refine ⟨⟨by omega,fit,?_,by intro;omega⟩,parent,fun _=>row⟩
    rw [row]
    refine ⟨by omega,by omega,by omega,fit.down (by omega),fit.down (by omega),l,r,quote,?_,?_⟩
    · rw [keep];exact left
    rw [show p+1+1=p+2 by omega,storedJ];exact right

#print axioms replacedPoint
end Reseat
end Repair
end WordRAM.FieldCPU
