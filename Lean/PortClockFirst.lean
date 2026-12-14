import PortClockRenew
import PortChartMotionRunner

/-! A genuine closed release cannot exhaust its heap without a winner:
the normalized station has positive defect. The literal ordered scan
therefore reaches the concrete snapshot-and-clock transition. -/
namespace PortClockShift
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open ParityPrice (Lex half)
open ParityGuard (Role move Closed)
open PortIndexPacket (price)
open PortLaunch.Records (ptr base)
open TensorBlocks (Table)
open StencilPort (header)
open PortRoster (Layout Roster)
open PortRecordStart (classAt original roles output Payload)
open PortScanArena (Arena Protected Masked)
open PortRecordBank (Trees)
open PortLaneColdLaunch (Init)
open PortLaneActual (task)
open PortScanRecovered (roster pool labels)
open PortWalkPath (Prepared)
open PortFreshBank (Session)
open PortLaunch (desk frontline)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z m v w : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {cost : Cmd}
  {prior : PortRosterBootPC.Ready t cost D x} {δ : Lex P} {e : Nat×Nat}
open ForestLine.Executable (Desk)
open PortScanTariff (packet)

theorem forced (quiet : Silent prior) :
    ∃ e,(FiveScan.run (task prior)).winner=some e := by
  have op := PortChart.Exit.OpenPhase.actual prior.toSorted.start
  obtain ⟨d,time,_,_,_⟩ := op.pulse quiet
  have timed : prior.toSorted.sample.timed D.sc=some d := by
    change (desk D.u D.sc t x).orderedTime none prior.toSorted.sample.R prior.toSorted.sample.C D.sc=some d
    rw [Desk.order_eq prior.toSorted.valid.sparse prior.toSorted.sample.rows prior.toSorted.sample.cols]
    exact time
  change (FiveScanFast.run (task prior)).1.time.map (half D.sc)=some d at timed
  rw [(FiveScanFast.agree _).1,(FiveScan.verified _).1] at timed
  rw [(FiveScan.verified _).1]
  rcases (FiveScan.receipt (task prior) (FiveScan.order (task prior))).2 with zero|⟨i,_,_,_,e,_⟩
  · rw [zero.2.2] at timed
    contradiction
  exact ⟨i,e⟩

def advance (t : Table) := snapshot ;;ₚ commit t

theorem actRun (p : Init (2*D.N) prior y trees) (wide : 128≤header t)
    (g : Protected t D.u (x.index 2) y z)
    (tape : ∀ i,128≤i → i<x.index 2 → z.index i=y.index i)
    (won : (FiveScan.run (task prior)).winner=some e)
    (out : PortLaneWholeOutput.decoded z=PortLaneProofBill.orient (task prior) e)
    (value : z.field 1=FiveScan.lookup (task prior) e)
    (high : 128≤z.index 101) (fee : price z (z.index 101)=FiveScan.due (task prior) e)
    (left : 128≤z.index (z.index 101+2)) (right : 128≤z.index (z.index 101+3)) :
    ∃ w, Runs D.sc D.u (advance t) z w (D.N*packet t D.u.n) ∧ Landed prior e w := by
  obtain ⟨v,c,a,b⟩ := snapshotRun D.sc D.u high left right
  have shield := g.trans (a.protection wide D (x.index 2))
  have keep (i) (l : 128≤i) (r : i<x.index 2) :=
    (a.keep i (by omega)).trans (tape i l r)
  have hi : v.index 101=z.index 101 := a.keep _ (by decide)
  have eq : price v (v.index 101)=FiveScan.due (task prior) e := by
    rw [hi,price,a.val];exact fee
  obtain ⟨w,d,m⟩ := moveRun p wide shield keep won (b.trans out)
    ((congrFun a.field _).trans value) (by omega) eq
  refine ⟨w,(c.seq d).mono ?_,m⟩
  have n := D.positive
  have cap := Nat.mul_le_mul_left D.N (show 68≤packet t D.u.n by unfold packet;omega)
  unfold Job.N at *
  omega

def select (t : Table) := PortLaneActual.contact t ;;ₚ advance t
def debit (prior : PortRosterBootPC.Ready t cost D x) :=
  (9*D.N+6*(FiveScan.reads (task prior)+1))*packet t D.u.n

theorem selected (p : Init (2*D.N) prior y trees) (wide : 128≤header t)
    (quiet : Silent prior) :
    ∃ w e,Runs D.sc D.u (select t) y w (debit prior) ∧ Landed prior e w := by
  obtain ⟨e,won⟩ := forced quiet
  obtain ⟨z,r,_,hit⟩ := PortLaneActualDeadline.actual p wide
  obtain ⟨out,value,fee,high,a,b,g,tape,_⟩ := hit e won
  obtain ⟨w,q,m⟩ := actRun p wide g tape won out value high fee a b
  refine ⟨w,e,(r.seq q).mono ?_,m⟩
  unfold debit
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 8,Nat.mul_assoc 9]
  omega

#print axioms forced
#print axioms actRun
#print axioms selected

end PortClockShift
