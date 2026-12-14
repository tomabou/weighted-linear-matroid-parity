import PortStripsMotion
import PortStripsMarket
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


structure Surface (t : Table) (u : Input F P) (R : Nat) (x : Ctrl F P)
    (r : Roster) (a : Desk F P) : Prop where
  panel : Plan t u R x r a
  board : Board t u R a x
  dir : a.Oriented

structure Scanned (t : Table) (u : Input F P) (R : Nat) (x : Ctrl F P)
    (r : Roster) (a : Desk F P) : Prop extends Surface t u R x r a where
  answer : PortZero.answer x=(post a).map (PortScanLift.edge (queueBase t u))
  ids : ∀i∈a.shelf.axes,x.index (ptr (queueBase t u) i+1)=i

theorem Bridge.stay (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (plan : Plan t u R x r f.desk) (wide : 128≤header t)
    (k : Bridge u.n R x y) :
    Circuit t u R d S v s y r q xs archive sc A rs E f w z₀ ∧
      Plan t u R y r f.desk := by
  have geo := plan.geo wide
  have m := h.keep (k.protect wide) (fun i lo hi=>k.keep i
    (by unfold mark at lo;omega) (.inr (by unfold stop;unfold mark at lo;omega)))
  refine ⟨m,PortRefresh.initial m (k.words (by omega) plan.words) ?_⟩
  intro i l
  exact (k.prices (by unfold ptr;omega)).trans (plan.prices i l)

theorem screenPrice (t : Table) (pos : 0<u.n) (p : Plan t u R x r a) :
    300*physical u.n*packet t u.n + (1052*physical u.n+168+
      (a.shelf.axes.length*packet t u.n+29)) ≤ 320*physical u.n*packet t u.n := by
  have le := Nat.mul_le_mul_right (packet t u.n) (axes p)
  have low := Nat.mul_le_mul_left (physical u.n) (show 68≤packet t u.n by unfold packet;omega)
  have many : 64≤physical u.n := by unfold physical;omega
  rw [Nat.mul_assoc 300,Nat.mul_assoc 320]
  omega

def screen (t : Table) := PortRefresh.redraw t ;;ₚ (wire t ;;ₚ PortZero.immediate t)

theorem screenRun (h : Circuit t u R d S v s x r q xs archive sc A rs E f w z₀)
    (p : Surface t u R x r f.desk) (wide : 128≤header t) :
    ∃ y,Runs sc u (screen t) x y (320*physical u.n*packet t u.n) ∧
      Circuit t u R d S v s y r q xs archive sc A rs E f w z₀ ∧
      Scanned t u R y r f.desk ∧ Shadow u.n R x y := by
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
    next,⟨⟨after,frame.copy (by omega) board,p.dir⟩,ans,?_⟩,?_⟩
  · intro i l
    have := plan.bound i l
    exact (frame.early (by unfold ptr;omega) (by unfold ptr;omega)).trans
      (bank.words.read i (plan.same.symm.subset l)).2.1
  intro i lo hi
  exact (frame.val _ (by omega)).trans (scores g i lo hi)

#print axioms screenRun
end PortStrips
