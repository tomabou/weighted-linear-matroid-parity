import PortAtlasDecision
/-! One actual discovery debits the previous scheduled scan, decreases
the waiting potential, and makes the successor legally scannable. -/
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
open FiveScanOuter (Snapshot Chain Step)
open PortPrefix (Certified Extends size)
open PortLedger (UniqueIn)
open PortBill (lines)
open PortClip (Linked)
open PortFreshLog (Stock)
open PortRisenCalendar (nextGrowth sameStock exactStep)
open PortZeroBill (note)
variable {boot : PortRosterBootPC.Ready t price D orig} {b : Cycle F P}
open PortOrder (Bridge Branch ReadFrame contact)
open PortClockShift (Stable)
variable {lft rgt : Nat}

structure Charged (t : Table) (D : Job F P) (orig : Ctrl F P)
    (prev : PortPrefix.Book F P) (c : Cycle F P) (x : Ctrl F P) : Prop where
  ready : Pending t D orig c x
  history : Tail D c ready.sample.shot
  paid : c.ledger=put prev ready.sample.shot

theorem initial (h : PortOrder.Observed boot δ x i j trees) :
    Charged t D orig (PortZeroBill.log boot) (bornAt h) x :=
  ⟨start h,initialTail h,rfl⟩

theorem Decision.wake {h : Pending t D orig c x} (d : Decision h b y i j)
    (history : Tail D c h.sample.shot) (wide : 128≤header t) (k : ¬test y (.le 36 37)) :
    ∃ c' z,Runs D.sc D.u (PortRole.rise t) y z (886*D.N+159) ∧
      Charged t D orig c.ledger c' z ∧ c'.desk.stock<c.desk.stock := by
  obtain ⟨no,disc⟩ := d.real.pi k
  obtain ⟨z,r,v,event,le⟩ := d.real.toPanel.rise wide d.real.raw no disc
  have rest : b.desk.stock≤c.desk.stock := by
    rw [Desk.stock,Desk.stock,d.waiting,no]
    simp
  obtain ⟨δ,nn,timed,eq⟩ := d.dated
  have link : Step h.sample.shot v.sample.shot := by
    apply exactStep nn timed
    change BoardCalendar.History D.sc (c.log.tick δ) (b.wake i j).log
    rw [←eq]
    exact event
  have same : c.ledger=(b.wake i j).ledger := d.ledger.symm
  obtain ⟨after,tail,_,_⟩ := issue v history same link
  refine ⟨_,z,r,⟨after,tail,?_⟩,Nat.lt_of_lt_of_le le rest⟩
  change put (b.wake i j).ledger v.sample.shot=put c.ledger after.sample.shot
  rw [←same];rfl

#print axioms Decision.wake
end PortAtlas
