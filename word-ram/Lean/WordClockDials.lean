
import WordClockTransfer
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

def firstLeg (sc:Scalars P) (x:Sheet F P) (lane:Bool) (sender:Nat) :=
  if lane then ParityPrice.half sc (hgt x sender-o x) else hgt x sender-o x

def Dials (sc:Scalars P) (u:Input F P) (x:Sheet F P) (dec:Coord→Option Nat)
    (N:Nat) (V:Store) (M:Nat→Int) (X:Tape F) (p sender:Nat)
    (names:Nat→Nat) (xs:List Nat) :=
  ∀i∈xs, ∃l r, Quote sc u x (pair sc x (sender,i)) l r ∧
    Label sc (Ground u) V M dec N (X.ix (p+1)) l ∧
    Label sc (Ground u) V M dec N (X.ix (names i+1)) r

theorem dials (ok:ReadyClock sc u x) (send:role x sender=.plus)
    (left:Label sc (Ground u) V M dec N (X.ix (p+1)) (firstLeg sc x lane sender))
    (right:∀i∈Alarm.raw x lane side,
      Label sc (Ground u) V M dec N (X.ix (names i+1)) (quoteKey sc x lane i)) :
    Dials sc u x dec N V M X p sender names (Cuts.bank x lane side) := by
  intro i mem
  rw [Cuts.bank,Alarm.stableAxis ok,List.mem_mergeSort] at mem
  obtain ⟨a,b,c⟩:=Alarm.laneInfo mem
  refine ⟨_,_,?_,left,right i mem⟩
  have eq:both x (sender,i)=lane:=by simpa [both,send] using c
  have quote:=Alarm.quotePair (g:=(sender,i)) ok.1 ok.2 send a b
  unfold Alarm.legs at quote
  rw [eq] at quote
  cases lane <;> exact quote

def Follows (x:Sheet F P) (s:FiveScanFast.Lane (task x)) (sender:Nat)
    (xs:List Nat) (colorAt:Nat→Nat) (arg cut slot:Nat) :=
  FiveScanFast.series (task x) s=(active xs colorAt arg cut slot).map (sender,·)

theorem follows {s:FiveScanFast.Lane (task x)}
    (v:Follows x s sender xs colorAt arg cut slot)
    (g:WordClockJump.Good xs colorAt J) (lim:cut≤xs.length) :
    match Cuts.pop xs colorAt J arg cut slot with
    | none => FiveScanFast.step (task x) s=none
    | some (i,j)=>∃s',FiveScanFast.step (task x) s=some ((sender,i),s') ∧
      Follows x s' sender xs colorAt arg cut j := by
  have a:=FiveScanFast.cursor (task x) s
  have b:=Cuts.exactPop (k:=arg) g lim slot
  unfold Follows at v
  rw [v,←b] at a
  cases eq:Cuts.pop xs colorAt J arg cut slot with
  | none=>
    rw [eq] at a
    cases step:FiveScanFast.step (task x) s
    · rfl
    rw [step] at a
    contradiction
  | some z=>
    obtain ⟨i,j⟩:=z
    rw [eq] at a
    cases step:FiveScanFast.step (task x) s with
    | none=>rw [step] at a;contradiction
    | some z=>
      obtain ⟨g,r⟩:=z
      rw [step] at a
      obtain ⟨key,tail⟩:=List.cons.inj a
      subst g
      exact ⟨r,rfl,tail⟩

#print axioms dials
#print axioms follows
end Reseat
end Repair
end WordRAM.FieldCPU
