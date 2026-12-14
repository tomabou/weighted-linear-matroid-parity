import PortShadowWorld
import PortStripsMotionGap

/-! Clone/stack gap invariant for the unmodified machine. -/
namespace PortShadow
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open TensorBlocks (Table)
open PortRoster (Roster Encoded Layout)
open PortScanArena (Arena Protected mark)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
open PortClip (Circuit noted pending awakening)
open BoardCalendar (Log History)
open PortChart.Exit (Books)
open PortChart.Exit.Sweeper (Clear)
open PortPulse (Archive wakeAt)
open PortPivot (Bid)
open FiveStore (Store)
open PortLedger (Record)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {d : Bid} {x y z : Ctrl F P}
    {i j k n R : Nat} {xs : List Nat} {r : Roster}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {z₀ : Record} {q : Log F P} {sc : Scalars P}
  {L : Type} {A : L→Nat→F} {rs : List L} {E : List Nat} {f : Frontline F P}
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {v : PortPrefix.Book F P} {s : Store F} {S : Labels} {w : Books P} {archive : Archive}
open PortChart.Exit.Sweeper (Within Plays Cue deck order sweep Complete Present Realized doneOnce)
open PortChart.Exit.Sweeper.Driver (price program)
open PortChart.Replay (Untouched)
open PortClip (Owners Tags)
variable {ds es : List Cue} {postS : Store F}
open PortLaunch.Records (ptr Item)
open PortClockShift (code)
open PortScanTariff (packet)
open ParityPrice (Lex)
open PortRecordStart (Sources Payload Banks)
open PortRecordBank (Trees labels)
open PortRole (Words bank bits)
variable {a : Desk F P} {cap : Option (Lex P)} {trees : Trees}
open PortRefresh (Plan Prices)
open PortDeadlineMerge (key)
variable {δ : Lex P}
open PortRefresh (task period)
open PortLaneProofBill (orient)
open PortWorld (pulse costOf)
open PortStrips (Preserved)
open ParityGuard (Closed)

theorem worldRunGap (D : Job F P)
    (h : Circuit t D.u R d S v s x r q xs archive D.sc A rs E f w z₀)
    (plan : Plan t D.u R x r f.desk) (wide : 128≤header t)
    (limit : f.desk.shelf.axes.length≤4*(8*D.u.n))
    (closed : Closed f.desk.s.g f.desk.shelf.M) (old : Signed D.u.n R x f.desk w) :
    ∃ e y, let δ := period D.sc D.u.n f.desk e
      Runs D.sc D.u (world t) x y (costOf t D.u.n (FiveScan.reads (task D.u.n f.desk none))+fee D.u.n) ∧
      (FiveScan.run (task D.u.n f.desk none)).winner=some e ∧
      PortClockShift.pair y=orient (task D.u.n f.desk none) e ∧ y.field 1=FiveScan.lookup (task D.u.n f.desk none) e ∧
      key y 10=δ ∧
      Circuit t D.u R d S v s y r (q.tick δ) xs archive D.sc A rs E (f.shift δ) (w.tick f.desk f.mark δ) z₀ ∧
      Plan t D.u R y r (f.shift δ).desk ∧ 0<δ ∧
      f.desk.timed (w.cap f.desk f.mark) D.sc=some δ ∧
      ¬Closed (f.shift δ).desk.s.g (f.shift δ).desk.shelf.M ∧ Preserved D.u.n R x y ∧
      Signed D.u.n R y (f.shift δ).desk (w.tick f.desk f.mark δ) ∧ PortStrips.Parked D.u.n R x y := by
  obtain ⟨e,z,j,win,pair,mat,dy,g,p,pos,time,hit,rect,aligned,saved⟩ :=
    PortStrips.pulseRunGap D h plan wide limit closed
  obtain ⟨y,k,m,h₁,p₁,d₁,out⟩ :=
    afterPulse g p wide (SignedAt.transport old plan.bound aligned) dy
  refine ⟨e,y,j.seq k,win,?_,?_,d₁,h₁,p₁,pos,time,hit,?_,out,?_⟩
  · unfold PortClockShift.pair at *
    rw [m.ix 106 (by omega),m.ix 107 (by omega)]
    exact pair
  · rw [m.field];exact mat
  · intro i lo hi
    have := PortRole.space h.arena wide
    exact (m.ix i (by unfold PortStrips.base at lo;omega)).trans (rect _ lo hi)
  refine saved.trans ?_
  intro i loc
  have := loc.left D.positive
  exact ⟨m.ix i (by omega),m.val i (by omega) (by unfold base;omega)⟩

#print axioms worldRunGap

end PortShadow
