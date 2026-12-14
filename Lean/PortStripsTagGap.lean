import PortStripsTag
import PortStripsColorGap

/-! Clone/stack gap invariant for the unmodified machine. -/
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


theorem State.screenGap (h : State t u R d S v s x r q xs archive sc A rs E f w z₀) (wide : 128≤header t) :
    ∃ y,Runs sc u (PortStrips.screen t) x y (320*physical u.n*packet t u.n) ∧
      State t u R d S v s y r q xs archive sc A rs E f w z₀ ∧ Scanned t u R y r f.desk ∧ Parked u.n R x y := by
  obtain ⟨y,m,a,b,g,park⟩ := screenRunGap h.circuit h.shape wide
  exact ⟨y,m,⟨a,b.toSurface,PortShadow.SignedAt.transport h.signed h.shape.panel.bound g⟩,b,park⟩

theorem State.colorGap (h : State t u R d S v s x r q xs archive sc A rs E f w z₀) (wide : 128≤header t)
    (m : Scanned t u R x r f.desk) (choice : post f.desk=some (i,j)) :
    ∃ y,Runs sc u (PortStrips.color t) x y (410*physical u.n+53) ∧
      Tagged t u R d S v s y r q xs archive sc A rs E f w z₀ i j ∧ Parked u.n R x y := by
  obtain ⟨y,k,c,p,b,e,o,l,val,park⟩ := m.colorRunGap h.circuit wide choice
  exact ⟨y,k,⟨⟨c,p,PortShadow.SignedAt.copy h.signed val⟩,o,e,b,l⟩,park⟩


#print axioms State.screenGap
#print axioms State.colorGap

end PortStrips
