import PortAtlasMove
import PortArmBranch
/-! The common body includes the physical predecessor climbs. Both
outcomes retain the actual pointer to the sender and the receiver. -/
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
open PortClip (roots rootsFee Tested)

abbrev Rooted (t : Table) (D : Job F P) (orig : Ctrl F P) (c : Cycle F P)
    (x y : Ctrl F P) (i j : Nat) :=
  Tested t D.u (orig.index 2) D.d (labels D) c.ledger (PortScanRecovered.start D)
    x y (roster D) c.log c.pool c.archive D.sc (PortPivot.normalized D.u) D.u.rows
    (ParityBud.ends (SinglePortStart.ordinary D.u ++ SinglePortStart.units D.u))
    c.line c.purse (c.now D) i j

structure End (t : Table) (D : Job F P) (orig : Ctrl F P) (before : PortPrefix.Book F P)
    (c : Cycle F P) (y : Ctrl F P) (i j : Nat) : Prop where
  ready : Pending t D orig c y
  hit : c.desk.meet=some (i,j)
  pair : pair y=(i,j)
  high : y.index 97=orig.index 2+24*D.N
  trace : ∃ x,Finale t D orig before c x i j ∧ Rooted t D orig c x y i j

theorem finish (wide : 128≤header t) (f : Finale t D orig q₁ c x i j)
    (b : Rooted t D orig c x y i j) : End t D orig q₁ c y i j := by
  have m := f.atHit
  have g := b.frame
  have a := b.circuit
  have low := m.plan.span wide
  have before (z) (lo : z<10 ∨ 36<z) (hi : z<orig.index 2) :
      y.index z=x.index z :=
    g.same z lo (by unfold PortArm.limit mark;omega)
  refine ⟨⟨a,⟨a.arena,a.prepared.loaded.space,a.prepared.resident.buffer.live.factors.dim,
    a.prepared.resident.data,m.plan.layout,?_,m.plan.payload.small,?_⟩,m.signed.move g.val,
    m.order,m.oriented,m.matrix,m.bare,m.room⟩,f.pair,b.pair,
    (before _ (by decide) (by omega)).trans m.high,x,f,b⟩
  · intro l ok
    rw [g.same _ (by unfold bank;omega) (by unfold bank mark;omega)]
    exact m.plan.words l ok
  intro l ok
  obtain ⟨lb,hi⟩ := m.plan.payload.small l ok
  unfold Item
  rw [before _ (by omega) (by omega),before _ (by omega) hi,g.val]
  exact m.plan.payload.read l ok

theorem End.relocate (h : End t D orig q₁ c y i j) (wide : 128≤header t) (dest : Nat) :
    End t D orig q₁ c (jump y dest) i j := by
  obtain ⟨x,f,b⟩ := h.trace
  exact finish wide f (b.relocate dest)

theorem End.tested (h : End t D orig q₁ c y i j) :
    test y (.le 18 11) ↔ c.desk.ancestorAt i≠c.desk.ancestorAt j := by
  obtain ⟨_,_,b⟩ := h.trace
  rw [test,b.flag,b.cursor.zero]
  change (if c.desk.ancestorAt i=c.desk.ancestorAt j then 1 else 0 : Nat)≤0 ↔ _
  by_cases eq : c.desk.ancestorAt i=c.desk.ancestorAt j <;> simp [eq]

def core (t : Table) := drive t ;;ₚ roots t

theorem coreRun (wide : 128≤header t) (h : PortOrder.Observed boot δ x i j trees) :
    ∃ y b u v, Runs D.sc D.u (core t) x y
      (charge t D (PortZeroBill.log boot) b.ledger+rootsFee D.u.n) ∧
      End t D orig (PortZeroBill.log boot) b y u v := by
  obtain ⟨z,b,u,v,r,p⟩ := firstPP wide h
  obtain ⟨y,s,g⟩ := p.atHit.actual.testRoots p.atHit.raw p.pair
  exact ⟨y,b,u,v,r.seq s,finish wide p g⟩

theorem End.pay (h : End t D orig q₁ c y i j) {budget : Nat}
    (cap : PortScanTariff.price t 176≤budget) (deg M : Nat) :
    charge t D q₁ c.ledger + rootsFee D.u.n + 2 ≤
      PortBill.cost (diff (spent D.u.n c.ledger) (spent D.u.n q₁)) (PortFuel.prices D.u.n budget deg M) := by
  let b := diff (spent D.u.n c.ledger) (spent D.u.n q₁)
  obtain ⟨_,f,_⟩ := h.trace
  have cap₀ := f.whole
  let L := amount D c.ledger-amount D q₁
  have many : 64≤D.N := by unfold Job.N;have := D.positive;omega
  have low := Nat.mul_le_mul (show D.N≤L by unfold L;omega)
    (show 68≤packet t D.u.n by unfold packet;omega)
  have bound := PortScanTariff.pay t D.positive cap deg M b (Nat.le_refl _)
  refine Nat.le_trans ?_ bound
  change 168*L*packet t D.u.n+(470*D.N+103)+2≤176*L*packet t D.u.n+b.index
  rw [Nat.mul_assoc 168,Nat.mul_assoc 176]
  omega

#print axioms coreRun
#print axioms End.pay
end PortAtlas
