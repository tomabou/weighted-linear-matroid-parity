import PortStripsScreen
import PortStripsSeekGap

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


theorem screenRunGap (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (p : Surface t u R x r f.desk) (wide : 128≤header t) :
    ∃ y,Runs sc u (screen t) x y (320*physical u.n*packet t u.n) ∧
      Circuit t u R d S v s y r q xs archive sc A rs E f w z₀ ∧
      Scanned t u R y r f.desk ∧ Shadow u.n R x y ∧ Parked u.n R x y := by
  have geo := p.panel.geo wide
  have live := h.phase.base.armed.ready.live
  obtain ⟨b,trees,c,g,bank,res,words,prices⟩ := PortRefresh.run h wide p.panel.words p.panel.prices none
  have plan := PortRefresh.initial res words prices
  have board := p.board.copy (tracks p.panel wide g)
  obtain ⟨k,m,wire⟩ := wireRun sc plan wide board
  have market := wire.market plan live p.dir bank
  have account := wire.account wide plan bank p.dir res.prepared.resident.buffer (onSupport res)
  obtain ⟨y,n,hold,ans⟩ := PortZero.execute account live market wire.queue
  have frame := wire.toBridge.hold hold
  obtain ⟨next,after⟩ := frame.stay res plan wide
  refine ⟨y,(c.seq (m.seq n)).mono (screenPrice t board.pos p.panel),
    next,⟨⟨after,frame.copy (by omega) board,p.dir⟩,ans,?_⟩,?_,?_⟩
  · intro i l
    have := plan.bound i l
    exact (frame.early (by unfold ptr;omega) (by unfold ptr;omega)).trans
      (bank.words.read i (plan.same.symm.subset l)).2.1
  · intro i lo hi
    exact (frame.val _ (by omega)).trans (scores g i lo hi)
  intro i site
  have lo := site.left board.pos
  have band := site.split board.pos
  exact ⟨(frame.keep i (by omega) (.inr (by unfold stop;omega))).trans
    (g.keep i (by omega) (.inr (by unfold extent at geo;omega))
      (by unfold PortRefresh.queue;omega)),
    (frame.val i (by omega)).trans (g.vals i (by unfold PortRefresh.heap;omega))⟩


#print axioms screenRunGap

end PortStrips
