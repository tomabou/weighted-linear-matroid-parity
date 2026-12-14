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

def combined (t : Table) := PortRole.recover t ;;ₚ PortFreshBank.address t

theorem combinedRun (sc : Scalars P) (h : Space t u x) (wide : 128≤header t)
    (ar : Arena t u R x) :
    ∃ y, Runs sc u (combined t) x y (162*physical u.n+62) ∧ Quiet x y ∧
      y.index 10=PortFreshBank.base t u ∧ y.index 12=extent t u ∧ y.index 36=R := by
  obtain ⟨v,e,m,k,p⟩ := PortRole.recoverRun sc h
  have stay : PortRefresh.Resident t u R x v := fun _ a=>m.same _ (by omega)
  obtain ⟨y,g,f,base₁,l,_⟩ := PortFreshBank.addressRun sc (stay.metadata ar h).2
  refine ⟨y,(e.seq g).mono (by unfold PortScanMeta.fee;omega),⟨?_,f.val.trans m.val,
    fun _ _=>congrFun (f.field.trans m.field) _,f.res.trans m.res⟩,
    base₁,l,(f.same _ (by decide)).trans (k.trans ar.first)⟩
  intro i b
  refine (f.same _ (by omega)).trans ?_
  rcases b with a|a|a
  · exact m.same _ (by omega)
  · exact p _ (by omega) (by omega)
  exact m.same _ (by omega)

#print axioms combinedRun
end PortStrips
