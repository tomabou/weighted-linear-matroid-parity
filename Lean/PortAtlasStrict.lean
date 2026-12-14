import PortAtlasCycle
/-! From a closed ordinary state through the exact positive deadline,
without a minimum-time oracle or precomputed address. -/
namespace PortAtlas
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortRecordBank (Trees)
open PortRecordStart (Banks output roles)
open PortFreshBank (Space)
open PortScanArena (Arena Protected)
open StencilRelink (Buffer)
open StencilStartup (directory)
open FiveBound (width)
open TensorBlocks (Table)
open StencilPort (header)
open PortLaunch.Records (base)
open ForestLine.Executable (Desk)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {trees : Trees}
    [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {D : Job F P} {price : Cmd}
open PortFreshBank (top)
open PortScanArena (mark)
open PortChart.Replay (Untouched hop jumped hopRun many manyRun)
variable {u : Input F P} {i j p q n m R : Nat}
open PortRole (Plan Rebuilt rebuild task)
open PortLaunch.Records (ptr Item)
open PortSeedPair (floor plant pad)
open PortScanTariff (packet)
open PortCold (Sealed)
variable {a : Desk F P} {prior : Request t price D x}
open PortLaneProofBill (orient)
open PortClockShift (snapshot snapshotRun pair)
variable {e : Nat×Nat} {v w : Ctrl F P}
open ParityPrice (Lex half)
open PortRole (bank bits armAt)
open PortClockShift (code shifted halve atHalf sweepRun delta cache)
open PortAtlasShift (role)
variable {δ : Lex P}
open PortClip (Circuit Tags)
open ForestLine.Executable (Frontline)
open PortChart.Exit (Books)
open PortPulse (Archive)
open PortLedger (Record)
open BoardCalendar (Log)
open PortPivot (Bid)
open PortRoster (Roster)
variable {J : Type} {A : J→Nat→F} {rs : List J} {E xs : List Nat}
  {f : Frontline F P} {s : FiveStore.Store F} {d : Bid} {S : Labels}
  {r : Roster} {book : PortPrefix.Book F P} {rec : Record}
  {q₀ : Log F P} {ac : Archive} {w₀ : Books P} {sc : Scalars P}
open PortScanRecovered (labels roster)
open PortOrder (Order)
open PortLaunch (orderedR orderedC canonicalAxes)
open ParityGuard (Closed)
open PortZero (post)
open PortChart.Exit.Sweeper (Clear)
open PortClip (noted)
open BoardCalendar (Sample)
open PortOuterDebit (put)
variable {orig : Ctrl F P}
variable {c : Cycle F P}


abbrev Cycle.duration (c : Cycle F P) (D : Job F P) (e : Nat×Nat) :=
  half D.sc (FiveScan.due (task D c.desk) e)

abbrev Cycle.clock (c : Cycle F P) (D : Job F P) :=
  c.desk.timed (c.purse.cap c.desk c.line.mark) D.sc

structure Due (D : Job F P) (c : Cycle F P) (e : Nat×Nat) : Prop where
  won : (FiveScan.run (task D c.desk)).winner=some e
  timed : c.clock D=some (c.duration D e)
  positive : 0<c.duration D e
  reached : let a := (c.advance (c.duration D e)).desk
            ¬Closed a.s.g a.shelf.M

theorem Panel.due (h : Panel t D orig c rec x) (quiet : post c.desk=none) :
    ∃ e,Due D c e := by
  obtain ⟨e,won⟩ := h.forced quiet
  obtain ⟨d,time,pos,_,opened⟩ := h.actual.phase.pulse (h.closed quiet)
  have timed : c.desk.orderedTime none (orderedR D) (orderedC D) D.sc=some d := by
    rw [Desk.order_eq h.actual.session.armed.ready.live.sparse
      (show (orderedR D).Perm c.desk.shelf.rows by rw [h.order.rows];exact (canonicalAxes D).2.1)
      (show (orderedC D).Perm c.desk.shelf.cols by rw [h.order.cols];exact (canonicalAxes D).2.2)]
    exact time
  change (FiveScanFast.run (task D c.desk)).1.time.map (half D.sc)=some d at timed
  rw [(FiveScanFast.agree _).1,PortClockShift.wonAt won] at timed
  have eq : d=c.duration D e := (Option.some.inj timed).symm
  subst d
  refine ⟨e,won,?_,pos,opened⟩
  have ph := h.actual.phase
  have uncapped : c.purse.cap c.desk c.line.mark=none :=
    PortChart.Exit.Books.capFree ph.forward
  unfold Cycle.clock
  rw [uncapped];exact time

def strict (t : Table) := rewind t ;;ₚ turn t
def fee (t : Table) (D : Job F P) (c : Cycle F P) :=
  (65*D.N+6*(FiveScan.reads (task D c.desk)+1))*packet t D.u.n

structure Arrived (t : Table) (D : Job F P) (orig : Ctrl F P) (c : Cycle F P) (rec : Record)
    (e : Nat×Nat) (y : Ctrl F P) : Prop where
  due : Due D c e
  shifted : Panel t D orig (c.advance (c.duration D e)) rec y
  pair : PortClockShift.pair y=orient (task D c.desk) e
  read : y.field 1=FiveScan.lookup (task D c.desk) e
  amount : PortIndexPacket.price y 12=c.duration D e

theorem Panel.run (h : Panel t D orig c rec x) (wide : 128≤header t)
    (quiet : post c.desk=none) :
    ∃ y e,Runs D.sc D.u (strict t) x y (fee t D c) ∧ Arrived t D orig c rec e y := by
  obtain ⟨e,b⟩ := h.due quiet
  let p := h.request
  have mem : Memory t D x := ⟨h.plan.space,h.actual.prepared.resident.buffer⟩
  obtain ⟨v,j,l,g⟩ := rewindRun (prior:=p) h.plan mem wide h.room b.won
  have a := g.plan wide h.room h.plan
  obtain ⟨y,k,m⟩ := turnRun a wide l.high
  have eq : delta D.sc v=c.duration D e := congrArg (half D.sc) l.due
  rw [eq] at m
  have active := m.circuit wide (g.circuit wide h.room h.actual)
  have d := active.shift (h.closed quiet) b.timed b.positive
  refine ⟨y,e,(j.seq k).mono ?_,b,⟨d,m.plan (f:=c.line) wide a,
    m.signed (g.signed h.plan wide h.signed),⟨h.order.rows,h.order.cols⟩,h.oriented,h.matrix,
    h.bare,h.room⟩,?_,(congrFun m.field 1).trans l.nonzero,m.amount⟩
  · have low := Nat.mul_le_mul_left D.N (show 68≤packet t D.u.n by unfold packet;omega)
    have n : 64≤D.N := by unfold Job.N;have := D.positive;omega
    change (58*D.N+6*(FiveScan.reads (task D c.desk)+1))*packet t D.u.n+(451*D.N+82)≤_
    unfold fee
    rw [Nat.add_mul (58*D.N),Nat.add_mul (65*D.N),Nat.mul_assoc 58,Nat.mul_assoc 65]
    omega
  rw [PortClockShift.pair,m.keep _ (by decide),m.keep _ (by decide)]
  exact l.pair

theorem Arrived.contact (h : Arrived t D orig c rec e y) :
    post (c.advance (c.duration D e)).desk≠none :=
  fun quiet=>h.due.reached (h.shifted.closed quiet)

#print axioms Panel.run
#print axioms Arrived.contact
end PortAtlas
