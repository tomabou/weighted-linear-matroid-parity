import PortAtlasColor
/-! The literal branch from an arbitrary current state. An immediate
contact goes straight to its pair. Otherwise the positive clock is
run and exactly one new role sweep obtains the preferred true pair. -/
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


def decideNext (t : Table) :=
  screen t ;;ₚ (fork (.le 92 1) (strict t ;;ₚ screen t) skip ;;ₚ PortOrder.color)

def weight (D : Job F P) (s : Page F P) := D.N+FiveScan.reads s.task
def toll (t : Table) (D : Job F P) (s : Page F P) := 148*weight D s*packet t D.u.n

structure Decision (h : Pending t D orig c x) (b : Cycle F P) (y : Ctrl F P)
    (i j : Nat) : Prop where
  real : Tagged t D orig b (b.now D) y i j
  dated : ∃ δ,0≤δ ∧ h.sample.timed D.sc=some δ ∧ b.log=c.log.tick δ
  ledger : b.ledger=c.ledger
  waiting : b.desk.waiting=c.desk.waiting

theorem quickCost (t : Table) (D : Job F P) (s : Page F P) :
    36*D.N*packet t D.u.n + (2+(263*D.N+13)) ≤ toll t D s := by
  have low := Nat.mul_le_mul_left D.N (show 68≤packet t D.u.n by unfold packet;omega)
  have n : 64≤D.N := by unfold Job.N;have := D.positive;omega
  unfold toll weight
  rw [Nat.mul_assoc 148,Nat.add_mul,Nat.mul_assoc 36]
  omega

theorem deepCost (t : Table) (D : Job F P) (c : Cycle F P) (s : Page F P)
    (eq : s.task=task D c.desk) :
    36*D.N*packet t D.u.n+((fee t D c+36*D.N*packet t D.u.n+1)+(263*D.N+13)) ≤
      toll t D s := by
  have low := Nat.mul_le_mul_left D.N (show 68≤packet t D.u.n by unfold packet;omega)
  have n : 64≤D.N := by unfold Job.N;have := D.positive;omega
  have fixed := Nat.mul_le_mul_right (packet t D.u.n) n
  unfold toll weight fee
  rw [eq,Nat.mul_assoc 148,Nat.add_mul D.N,Nat.add_mul (65*D.N),Nat.mul_assoc 36,
    Nat.mul_assoc 65,Nat.mul_assoc 6,Nat.add_mul,Nat.one_mul]
  omega

theorem Panel.decide (h : Pending t D orig c x) (wide : 128≤header t) :
    ∃ b y i j,Runs D.sc D.u (decideNext t) x y (toll t D h.sample.shot) ∧ Decision h b y i j := by
  obtain ⟨v,r,a⟩ := h.screenRun wide
  cases e : post c.desk with
  | some win =>
    obtain ⟨i,j⟩ := win
    obtain ⟨y,s,p⟩ := a.color wide e
    have n := Runs.no (a.positions e).1 (Runs.skip D.sc D.u v) (strict t ;;ₚ screen t)
    refine ⟨c,y,i,j,(r.seq (n.seq s)).mono (quickCost t D h.sample.shot),
      p,⟨0,Std.le_refl _,h.instant (by rw [e];simp),(PortPriorityWitness.tickZero _).symm⟩,rfl,rfl⟩
  | none =>
    obtain ⟨w,l,k,d⟩ := a.toPanel.run wide e
    obtain ⟨z,m,f⟩ := d.shifted.screenRun wide
    have n := Runs.yes (a.zero e) (k.seq m) skip
    obtain ⟨⟨i,j⟩,chosen⟩ := Option.ne_none_iff_exists'.mp d.contact
    obtain ⟨y,s,p⟩ := f.color wide chosen
    have time := h.deferred e
    exact ⟨_,y,i,j,(r.seq (n.seq s)).mono (deepCost t D c h.sample.shot time.1),p,
      ⟨_,Std.le_of_lt d.due.positive,time.2.trans d.due.timed,rfl⟩,rfl,rfl⟩

#print axioms Panel.decide
end PortAtlas
