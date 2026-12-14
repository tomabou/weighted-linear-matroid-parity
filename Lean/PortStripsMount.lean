import PortStripsAppend
import PortStripsBoth
namespace PortStrips
open PortWorld
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key Word sweep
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
open ForestLine.Executable (Shelf Clip)
open PortChart.Exit.Sweeper (scan probe sweep order)
open PortRoster (edit)
open PortRoster.Stem (active)
open PortRoster.Roles (Notice leftClass rightClass)
open PortClip (painted site)
variable {next old : Desk F P}

def mount (t : Table) := orient t ;;ₚ fork (.le 43 16) (both 1 3) (both 3 1)

theorem FoldAt.sized (h : FoldAt old next r i) (plan : Plan t u R x r next) :
    i<physical u.n ∧ old.shelf.D.length<physical u.n ∧ old.shelf.E.length<physical u.n := by
  have sub : next.shelf.axes⊆List.range (physical u.n) :=
    fun _ m=>List.mem_range.mpr (plan.bound _ m)
  have len := ParityDefect.subset_bound plan.clear sub
  simp only [Shelf.axes,Shelf.rows,Shelf.cols,List.length_append,List.length_range] at len
  obtain ⟨_,_,a⟩ := h
  rcases a with ⟨_,d,e⟩|⟨_,d,e⟩
  · rw [d,e,List.length_cons,List.length_cons] at len
    exact ⟨plan.bound _ (by simp [Shelf.axes,Shelf.rows,d]),by omega,by omega⟩
  rw [d,e,List.length_cons,List.length_cons] at len
  exact ⟨plan.bound _ (by simp [Shelf.axes,Shelf.cols,e]),by omega,by omega⟩

theorem mountRun (sc : Scalars P) (wide : 128≤header t)
    (board : Board t u R old x)
    (plan : Plan t u R x r next) (fact : FoldAt old next r i)
    (cache : x.index (scratch u.n R)=i) :
    ∃ y,Runs sc u (mount t) x y (554*physical u.n+121) ∧
      Fence u.n R x y ∧ Board t u R next y := by
  have geo := plan.geo wide
  obtain ⟨bound,row,col⟩ := fact.sized plan
  obtain ⟨v,c,k,p,one,slot⟩ := orientRun sc plan wide cache bound
  have bd := board.copy (y:=v) (fun _ l _=>k.keep _ (by unfold base at l;omega))
  obtain ⟨b,n,a⟩ := fact
  rcases a with ⟨code,d,e⟩|⟨code,d,e⟩
  · have m : test v (.le 43 16) := by change v.index 43≤v.index 16;rw [slot,code,one];decide
    obtain ⟨y,f,r,g⟩ := both1 sc bd geo.2.2.2 p row col next b n d e
    exact ⟨y,(c.seq (Runs.yes m f (both 3 1))).mono (by omega),(Fence.ofQuiet k).trans r,g⟩
  have m : ¬test v (.le 43 16) := by
    change ¬v.index 43≤v.index 16;rw [slot,code,one];decide
  obtain ⟨y,f,r,g⟩ := both3 sc bd geo.2.2.2 p col row next b n e d
  exact ⟨y,(c.seq (Runs.no m f (both 1 3))).mono (by omega),(Fence.ofQuiet k).trans r,g⟩

#print axioms mountRun
end PortStrips
