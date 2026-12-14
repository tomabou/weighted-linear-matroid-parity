import PortAtlasTransport
import PortOrderReceipt
import PortRoleCircuit
/-! One state for all pre-contraction ordinary events, including
arbitrarily many repeated changes before the first PP collision. -/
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

structure Cycle (F P : Type) where
  line : Frontline F P
  log : Log F P
  archive : Archive
  purse : Books P
  ledger : PortPrefix.Book F P
  pool : List Nat

variable {c : Cycle F P}

abbrev Cycle.desk (c : Cycle F P) := c.line.desk

def Cycle.advance (c : Cycle F P) (δ : Lex P) : Cycle F P :=
  {c with
    line := c.line.shift δ, log := c.log.tick δ,
    purse := c.purse.tick c.desk c.line.mark δ}

def Cycle.wake (c : Cycle F P) (i j : Nat) : Cycle F P :=
  {c with
    line := c.line.rising i j, log := c.log.wake (c.line.pool j) i j,
    archive := PortPulse.wakeAt c.archive c.desk j}

abbrev Cycle.now (c : Cycle F P) (D : Job F P) := PortClip.pending D.u c.archive
abbrev Cycle.old (c : Cycle F P) (D : Job F P) := noted D.u c.archive

abbrev Actual (t : Table) (D : Job F P) (orig : Ctrl F P) (c : Cycle F P) (rec : Record)
    (x : Ctrl F P) :=
  Circuit t D.u (orig.index 2) D.d (labels D) c.ledger (PortScanRecovered.start D)
    x (roster D) c.log c.pool c.archive D.sc (PortPivot.normalized D.u) D.u.rows
    (ParityBud.ends (SinglePortStart.ordinary D.u ++ SinglePortStart.units D.u))
    c.line c.purse rec

structure Panel (t : Table) (D : Job F P) (orig : Ctrl F P) (c : Cycle F P) (rec : Record)
    (x : Ctrl F P) : Prop where
  actual : Actual t D orig c rec x
  plan : Plan t D (orig.index 2) c.desk x
  signed : Signed D x
  order : Order D c.desk
  oriented : c.desk.Oriented
  matrix : c.desk.shelf.M=(PortPivot.phase2 D.u D.d).M
  bare : ∀ i,c.line.mark i=none
  room : vault t D.u+spanShadow D.u≤orig.index 2

abbrev Pending (t : Table) (D : Job F P) (orig : Ctrl F P) (c : Cycle F P)
    (x : Ctrl F P) := Panel t D orig c (c.now D) x
abbrev Noted (t : Table) (D : Job F P) (orig : Ctrl F P) (c : Cycle F P)
    (x : Ctrl F P) := Panel t D orig c (c.old D) x

def Panel.request (h : Panel t D orig c rec x) : Request t skip D orig :=
  ⟨c.desk,h.matrix⟩

theorem Panel.clear (h : Panel t D orig c rec x) : Clear c.line := by
  intro i r g
  have t := g.2.2
  rw [h.bare] at t
  contradiction

theorem Panel.closed (h : Panel t D orig c rec x) (quiet : post c.desk=none) :
    Closed c.desk.s.g c.desk.shelf.M := by
  have eq : c.desk.meet=none ∧ c.desk.discover=none := by
    change PortZero.links c.desk.meet c.desk.discover=none at quiet
    cases e : c.desk.meet <;> simp [e,PortZero.links] at quiet ⊢
    exact quiet
  exact h.actual.session.armed.ready.live.closed eq.1 eq.2

theorem Panel.forced (h : Panel t D orig c rec x) (quiet : post c.desk=none) :
    ∃ e,(FiveScan.run (task D c.desk)).winner=some e := by
  obtain ⟨d,time,_,_,_⟩ := h.actual.phase.pulse (h.closed quiet)
  have timed : c.desk.orderedTime none (orderedR D) (orderedC D) D.sc=some d := by
    rw [Desk.order_eq h.actual.session.armed.ready.live.sparse
      (show (orderedR D).Perm c.desk.shelf.rows by rw [h.order.rows];exact (canonicalAxes D).2.1)
      (show (orderedC D).Perm c.desk.shelf.cols by rw [h.order.cols];exact (canonicalAxes D).2.2)]
    exact time
  change (FiveScanFast.run (task D c.desk)).1.time.map (half D.sc)=some d at timed
  rw [(FiveScanFast.agree _).1,(FiveScan.verified _).1] at timed
  rw [(FiveScan.verified _).1]
  rcases (FiveScan.receipt (task D c.desk) (FiveScan.order (task D c.desk))).2 with zero|⟨i,_,_,_,e,_⟩
  · rw [zero.2.2] at timed
    contradiction
  exact ⟨i,e⟩

#print axioms Panel.forced
end PortAtlas
