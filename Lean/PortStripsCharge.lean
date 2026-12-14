import PortStripsIssue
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


theorem Charged.wake (h : Charged t D R d S s x r A rs E c prev)
    (m : Decision t D R d S s y r A rs E (c.advance δ) i j)
    (nn : 0≤δ) (date : h.ready.state.page.timed D.sc=some δ)
    (wide : 128≤header t) (neg : ¬test y (.le 36 37)) :
    ∃ b z,Runs D.sc D.u (PortRole.rise t) y z (886*D.N+159) ∧
      Charged t D R d S s z r A rs E b c.ledger ∧ b.desk.stock<c.desk.stock := by
  obtain ⟨z,r,after,hist,less⟩ := m.rise wide neg
  have step : Step h.ready.state.page.shot after.state.page.shot := exactStep nn date hist
  have ready := after.issue h.history rfl step
  have no := (m.atHit.pi neg).1
  have rest : (c.advance δ).desk.stock≤c.desk.stock := by
    rw [Desk.stock,Desk.stock,show (c.advance δ).desk.waiting=c.desk.waiting from rfl,no]
    simp
  exact ⟨_,z,r,ready,Nat.lt_of_lt_of_le less rest⟩

variable {q₁ q₂ q₃ : PortPrefix.Book F P}
def toll (t : Table) (D : Job F P) (s : Page F P) := 1024*weight D s*packet t D.u.n
def charge (t : Table) (D : Job F P) (v b : PortPrefix.Book F P) :=
  1040*(amount D b-amount D v)*packet t D.u.n

theorem exactCharge (h : Charged t D R d S s x r A rs E c q₁) :
    amount D c.ledger=amount D q₁+weight D h.ready.state.page.shot ∧
    Extends q₁ c.ledger ∧ size q₁<size c.ledger := by
  have eq := congrArg PhaseMachine.Bill.scan
    (PortOuterDebit.debit q₁ h.ready.state.page.shot D.u.n)
  rw [←h.paid] at eq
  change amount D c.ledger-amount D q₁=weight D h.ready.state.page.shot at eq
  have n : 64≤D.N := by unfold Job.N;have := D.positive;omega
  have pos : 0<weight D h.ready.state.page.shot := by unfold weight;omega
  have mm := PortOuterDebit.more q₁ h.ready.state.page.shot
  rw [←h.paid] at mm
  exact ⟨by omega,mm.1,by omega⟩

theorem stepCharge (h : Charged t D R d S s x r A rs E c q₁) :
    toll t D h.ready.state.page.shot+(886*D.N+159)+2≤charge t D q₁ c.ledger := by
  have n : 64≤D.N := by unfold Job.N;have := D.positive;omega
  have low := Nat.mul_le_mul_left (weight D h.ready.state.page.shot)
    (show 68≤packet t D.u.n by unfold packet;omega)
  have ge : D.N≤weight D h.ready.state.page.shot := Nat.le_add_right _ _
  unfold toll charge
  rw [(exactCharge h).1,Nat.add_sub_cancel_left,Nat.mul_assoc 1024,Nat.mul_assoc 1040]
  omega

theorem telescope (t : Table) (a : amount D q₁≤amount D q₂) (b : amount D q₂≤amount D q₃) :
    charge t D q₁ q₂+charge t D q₂ q₃=charge t D q₁ q₃ := by
  unfold charge
  rw [←Nat.add_mul,←Nat.mul_add,show amount D q₂-amount D q₁+(amount D q₃-amount D q₂)=
    amount D q₃-amount D q₁ from by omega]

theorem pay (t : Table) (D : Job F P) (v b : PortPrefix.Book F P)
    {budget : Nat} (cap : PortScanTariff.price t 1040≤budget) (deg M : Nat) :
    charge t D v b ≤
      PortBill.cost (diff (spent D.u.n b) (spent D.u.n v)) (PortFuel.prices D.u.n budget deg M) := by
  let q := diff (spent D.u.n b) (spent D.u.n v)
  exact Nat.le_trans (Nat.le_add_right _ q.index)
    (PortScanTariff.pay t D.positive cap deg M q (Nat.le_refl _))

#print axioms Charged.wake
#print axioms exactCharge
#print axioms stepCharge
#print axioms pay
end PortStrips

