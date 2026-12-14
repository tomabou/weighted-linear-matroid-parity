import PortStripsFence
namespace PortStrips
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word
open PortBill (physical)
open PortRecordBank (Trees)
open PortScanArena (Arena Protected mark)
open TensorBlocks (Table)
open StencilPort (header)
set_option maxHeartbeats 2600000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd} {prior : Request t price D x}
open PortRoster (Roster)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending)
open BoardCalendar (Log)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
open PortRole (Words)
open PortRefresh (Plan Prices)
open PortScanTariff (packet)
open PortLaunch.Records (ptr)
open ParityGuard (Closed)
variable {u : Input F P} {R : Nat} {r : Roster} {a : Desk F P} {d : Bid}
  {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E xs : List Nat} {f : Frontline F P}
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}


open PortRefresh (Filled)
open PortDeadlineMerge (key)
open PortRole (bank)
open PortZero (post)
variable {i j : Nat}

open PortOrder (contact Branch)
open PortClockShift (pair Stable)
open PortChart.Replay (jumped hop hopRun)
open PortClip (capture)

open BoardCalendar (Sample)
open PortLedger (UniqueIn)
open ParityPrice (Lex)
open PortRefresh (task period)
variable {δ : Lex P}

open PortAtlas (Cycle Page Tail amount weight extendMore appendStep)
open PortCue (Invoiced SettledLedger ActiveClaims)
open PortBill (lines)
open PortPulse (wakeAt)
open PortClockShift (pair)
open PortPrefix (spent diff Certified Extends size)
open PortRisenCalendar (nextGrowth sameStock exactStep)
open PortOuterDebit (put)
open FiveScanOuter (Chain Step Snapshot)
variable {c b : Cycle F P} {prev cur later : PortPrefix.Book F P}

open PortOrder (Quiet Word commands commandsRun endAt)
open PortFreshBank (Space Stored)
open PortRefresh (initial)
open PortShadow (Signed Static)
open PortClip (Encounter)
open PortChart.Replay (Untouched)
variable {k : Nat} {ys : List Nat}
open PeelArray (Block)
variable {n p l b₀ e : Nat}

def lodge : List Atom := [.get 44 39,.dec 44,.dec 44,.dec 44,.save 39 44,.save 44 40,
    .inc 44,.save 44 41,.inc 44,.save 44 42]

structure Entry (x : Ctrl F P) (p i j l : Nat) : Prop where
  address : x.index 39=p
  fst : x.index 40=i
  snd : x.index 41=j
  last : x.index 42=l

structure Lodged (x y : Ctrl F P) (p b₀ i j l : Nat) : Prop where
  keep : ∀ q, q≠44 → q≠p → q<b₀ ∨ b₀+3≤q → y.index q=x.index q
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result
  written : y.index p=b₀
  block : Block y.index b₀ [i,j,l]

theorem lodgeRun (sc : Scalars P) (u : Input F P) (h : Entry x p i j l)
    (atB : x.index p=b₀+3) (lo : 96<p) (hi : p<b₀) :
    ∃ y,Runs sc u (block lodge) x y 10 ∧ Lodged x y p b₀ i j l := by
  let y := after sc x lodge
  let v := setI (setI (setI (setI x 44 (b₀+3)) 44 (b₀+2)) 44 (b₀+1)) 44 b₀
  let w := setI (setI (setI (setI (setI (setI v p b₀) b₀ i) 44 (b₀+1)) (b₀+1) j)
    44 (b₀+2)) (b₀+2) l
  have eq : y=w := by
    simp [y,w,v,lodge,after,act,setI,ParityMachine.put,h.address,h.fst,h.snd,h.last,atB,
      show 40≠p by omega,show 41≠p by omega,show 42≠p by omega,show 44≠p by omega,
      show 41≠b₀ by omega,show 42≠b₀ by omega,show 44≠b₀ by omega,
      show 42≠b₀+1 by omega,show 44≠b₀+1 by omega]
  refine ⟨y,straight sc u x lodge,?_⟩
  rw [eq]
  refine ⟨?_,rfl,rfl,rfl,?_,?_⟩
  · intro q n e b
    simp only [w,v,set_ne _ _ n,set_ne _ _ e,set_ne _ _ (show q≠b₀ by omega),
      set_ne _ _ (show q≠b₀+1 by omega),set_ne _ _ (show q≠b₀+2 by omega)]
  · simp only [w,set_ne _ _ (show p≠44 by omega),set_ne _ _ (show p≠b₀ by omega),
      set_ne _ _ (show p≠b₀+1 by omega),set_ne _ _ (show p≠b₀+2 by omega),set_eq]
  simp [w,Block,setI,ParityMachine.put,show b₀≠44 by omega,show b₀+1≠44 by omega]

#print axioms lodgeRun
end PortStrips
