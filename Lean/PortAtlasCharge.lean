import PortAtlasWakeNext
/-! The fee of each physical measurement telescopes against the
literal receipt log. The following inequalities include loop control,
all zero scans, and one PI mutation per nonterminal iteration. -/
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
open PortPrefix (spent diff)
variable {q₁ q₂ q₃ : PortPrefix.Book F P}


def amount (D : Job F P) (v : PortPrefix.Book F P) := (spent D.u.n v).scan
def charge (t : Table) (D : Job F P) (v b : PortPrefix.Book F P) :=
  168*(amount D b-amount D v)*packet t D.u.n

theorem exactCharge (h : Charged t D orig q₁ c x) :
    amount D c.ledger=amount D q₁+weight D h.ready.sample.shot ∧
    Extends q₁ c.ledger ∧ size q₁<size c.ledger := by
  have eq := congrArg PhaseMachine.Bill.scan
    (PortOuterDebit.debit q₁ h.ready.sample.shot D.u.n)
  rw [←h.paid] at eq
  change amount D c.ledger-amount D q₁=weight D h.ready.sample.shot at eq
  have n : 64≤D.N := by unfold Job.N;have := D.positive;omega
  have pos : 0<weight D h.ready.sample.shot := by unfold weight;omega
  have mm := PortOuterDebit.more q₁ h.ready.sample.shot
  rw [←h.paid] at mm
  exact ⟨by omega,mm.1,by omega⟩

theorem stepCharge (h : Charged t D orig q₁ c x) :
    toll t D h.ready.sample.shot+(886*D.N+159)+2≤charge t D q₁ c.ledger := by
  have n : 64≤D.N := by unfold Job.N;have := D.positive;omega
  have low := Nat.mul_le_mul_left (weight D h.ready.sample.shot)
    (show 68≤packet t D.u.n by unfold packet;omega)
  have ge : D.N≤weight D h.ready.sample.shot := Nat.le_add_right _ _
  unfold toll charge
  rw [(exactCharge h).1,Nat.add_sub_cancel_left,Nat.mul_assoc 148,Nat.mul_assoc 168]
  omega

theorem telescope (t : Table) (a : amount D q₁≤amount D q₂) (b : amount D q₂≤amount D q₃) :
    charge t D q₁ q₂+charge t D q₂ q₃=charge t D q₁ q₃ := by
  unfold charge
  rw [←Nat.add_mul,←Nat.mul_add,show amount D q₂-amount D q₁+(amount D q₃-amount D q₂)=
    amount D q₃-amount D q₁ from by omega]

theorem extendMore (a : Extends q₁ q₂) (b : Extends q₂ q₃) : Extends q₁ q₃ :=
  ⟨a.same.trans b.same,a.edits.trans b.edits,a.reads.trans b.reads,
    a.outer.trans b.outer,a.inner.trans b.inner⟩

theorem pay (t : Table) (D : Job F P) (v b : PortPrefix.Book F P)
    {budget : Nat} (cap : PortScanTariff.price t 168≤budget) (deg M : Nat) :
    charge t D v b ≤
      PortBill.cost (diff (spent D.u.n b) (spent D.u.n v)) (PortFuel.prices D.u.n budget deg M) := by
  let q := diff (spent D.u.n b) (spent D.u.n v)
  exact Nat.le_trans (Nat.le_add_right _ q.index)
    (PortScanTariff.pay t D.positive cap deg M q (Nat.le_refl _))

#print axioms exactCharge
#print axioms stepCharge
#print axioms pay
end PortAtlas
