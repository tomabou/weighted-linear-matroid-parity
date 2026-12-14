import PortStripsRise
import PortStripsTagGap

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


theorem Decision.riseGap (h : Decision t D R d S s x r A rs E c i j)
    (wide : 128≤header t) (pi : ¬test x (.le 36 37)) :
    ∃ y,Runs D.sc D.u (PortRole.rise t) x y (886*D.N+159) ∧
      Done t D R d S s y r A rs E (c.wake i j) ∧
      BoardCalendar.History D.sc c.log (c.wake i j).log ∧
      (c.wake i j).desk.stock<c.desk.stock ∧ Parked D.u.n R x y := by
  obtain ⟨no,disc⟩ := h.atHit.pi pi
  have old := h.atHit.circuit
  have geo := h.atHit.shape.panel.geo wide
  obtain ⟨y,k,fr,m,words,hist,small,clear⟩ :=
    PortRole.riseRun old wide h.clear h.atHit.raw no disc (idleSlot old disc)
      h.atHit.shape.panel.words
  have tracks : Preserved D.u.n R x y := by
    intro l low hi
    unfold base at low
    unfold output at hi
    exact fr.keep _ (by omega) (.inl (by unfold mark;omega)) (.inl (by unfold bank;omega))
  have bd := h.atHit.shape.board.copy tracks
  have prices : Prices t D.u y c.desk := by
    intro i n
    rw [key,fr.val]
    exact h.atHit.shape.panel.prices _ n
  have signed := PortShadow.SignedAt.copy h.atHit.signed fr.val
  refine ⟨y,k,⟨⟨m,⟨PortRefresh.initial m words prices,
    ⟨bd.pos,bd.B,bd.D,bd.N,bd.E,bd.rows,bd.cols⟩,h.atHit.shape.dir⟩,
    ?_⟩,clear,ActiveClaims.awake h.owns i j,h.settled no disc⟩,hist,small,?_⟩
  · exact fun i m=> signed i m
  intro l site
  have lo := site.left D.positive
  exact ⟨fr.keep l (by omega) (.inr (by unfold mark;omega)) (.inr (by unfold bank;omega)),
    congrFun fr.val l⟩


#print axioms Decision.riseGap

end PortStrips
