import BoardEpochOrdinary
import PortAtlasPublic
import PortCopyCase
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

theorem coreCharts (wide : 128≤header t) (h : PortOrder.Observed boot δ x i j trees) :
    ∃ y b u v, Runs D.sc D.u (core t) x y
      (charge t D (PortZeroBill.log boot) b.ledger+rootsFee D.u.n) ∧
      End t D orig (PortZeroBill.log boot) b y u v ∧ PortEpoch.Complete D b := by
  obtain ⟨z,b,u,v,r,p,_,charts⟩ := chartsFirst wide h
  obtain ⟨y,s,g⟩ := p.atHit.actual.testRoots p.atHit.raw p.pair
  exact ⟨y,b,u,v,r.seq s,finish wide p g,charts⟩


end PortAtlas
namespace PortAtlasPC
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open TensorBlocks (Table)
open StencilPort (header)
open PortLaneColdLaunch (Init cursor middle)
open RollKernel (Recipe)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortController (join step)
open PortTracked (body)
open PortBill (physical)
open ParityPrice (Lex)
open PortDiscoveryWake (Lit front land motion)
open PortPrimePC (Landed fee)
open PortAtlas (Cycle End charge core)
open PortClip (rootsFee)
open PortPrimePanel (landAt prefixAt place)
open PortZeroBill (log)
open PortNative (Interior)
open PortOrder (probe detect Observed)
open PortChart.PriceBank (program)
set_option maxHeartbeats 3400000
set_option maxRecDepth 7300
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortRosterBootPC.Ready t price D z} {k K i j : Nat} {δ : Lex P}

open PortOrderProgram (left entry)
open PortOrderPanel (lead resume)
open PortNativePC (beginAt)


open PortTracked (debit start)
open PortResidual (period)
variable {u : Input F P} {c C : Nat}

open PortPrefix (spent diff)
open PortResidual (tariff)
open PortDispatchLedger (kernel)
theorem segmentCharts (a : Recipe .rect (2*k) (4*k+1))
    {prior : PortRosterBootPC.Ready a.tab price D z}
    (wide : 128≤header a.tab) (reject ret same cross : Nat)
    (right gap tail : Program) (pc : x.pc=resume a price) (h : Observed prior δ x i j trees) :
    ∃ (y : Ctrl F P) (b : Cycle F P) (l r n : Nat),
      Segment (step (body a price reject ret (site a price same cross right) gap tail) D.sc D.u) x y n ∧
      n≤charge a.tab D (log prior) b.ledger+rootsFee D.u.n+2 ∧ Reached prior b y l r same cross ∧ PortEpoch.Complete D b := by
  obtain ⟨v,b,l,r,run,out,charts⟩ := PortAtlas.coreCharts wide h
  have trueEdge : test v (.le 18 11) → land b l r same cross=cross := by
    intro e
    simp only [land,out.tested.mp e,↓reduceIte]
  have falseEdge : ¬test v (.le 18 11) → land b l r same cross=same := by
    intro e
    have p : b.desk.ancestorAt l=b.desk.ancestorAt r :=
      Decidable.of_not_not (mt out.tested.mpr e)
    simp only [land,p,↓reduceIte]
  obtain ⟨n,w,k⟩ := PortSplitPC.segment a price reject ret cross same (left a price)
    right gap tail (.le 18 11) run (pc.trans (entry a price).symm) _ trueEdge falseEdge
  rw [align] at w
  exact ⟨_,b,l,r,n,w,k,⟨out.relocate wide _,rfl⟩,charts⟩

theorem runCharts (a : Recipe .rect (2*k) (4*k+1))
    {prior : PortRosterBootPC.Ready a.tab price D z}
    (h : Init (2*D.N) prior x trees) (wide : 128≤header a.tab) (reject ret same cross : Nat)
    (right gap tail : Program) (pc : x.pc=cursor a price) :
    ∃ (y : Ctrl F P) (b : Cycle F P) (l r n : Nat),
      Segment (step (body a price reject ret (site a price same cross right) gap tail) D.sc D.u) x y n ∧
      n≤fee prior 16+(charge a.tab D (log prior) b.ledger+rootsFee D.u.n+2) ∧
      Reached prior b y l r same cross ∧ PortEpoch.Complete D b := by
  obtain ⟨v,_,walk,lim,loc,_,_,_,_,hit⟩ :=
    PortOrderPanel.run a h wide reject ret (next a price same cross right) gap tail pc
  obtain ⟨y,b,l,r,n,k,p,e⟩ := segmentCharts a wide reject ret same cross right gap tail loc hit
  exact ⟨y,b,l,r,_,join walk k,by rw [Nat.add_comm];exact Nat.add_le_add lim p,e⟩

#print axioms segmentCharts
#print axioms runCharts
theorem firstCharts (a : Recipe .rect (2*k) (4*k+1))
    (reject ret same cross : Nat) (right gap tail : Program)
    (ht : D.header=header a.tab) (wide : 128≤header a.tab)
    (hc : PortSeedStage.threshold a.tab≤c) (deg : Nat) (st : PortTracked.Start a.tab price D x) :
    ∃ (w y : Ctrl F P) (prior : PortRosterBootPC.Ready a.tab price D w) (b : Cycle F P) (n : Nat),
      Segment (step (body a price reject ret (middle a price
        (prefixCode a price same cross right)) gap tail) D.sc D.u) x y n ∧
      n≤period a c deg D.u.n+(fee prior 16 + (charge a.tab D (log prior) b.ledger+rootsFee D.u.n+2)) ∧ ∃ l r, Reached prior b y l r same cross ∧ PortEpoch.Complete D b := by
  obtain ⟨w,z,prior,trees,i,walk,b,initial⟩ := PortLaneColdLaunch.enter a reject ret
    (prefixCode a price same cross right) gap tail ht wide hc deg st
  have init := PortZeroPC.relocate (PortZeroPC.jumped z (cursor a price)) initial wide
  obtain ⟨y,b₁,l₁,r₁,n,r,s,q⟩ := runCharts a init wide reject ret same cross right gap tail rfl
  exact ⟨w,y,prior,b₁,n+i,join walk r,by omega,l₁,r₁,q⟩

theorem rawCharts (a : Recipe .rect (2*k) (4*k+1)) (reject ret same cross : Nat)
    (right gap tail : Program) (wide : 128≤header a.tab)
    (hc : PortSeedStage.threshold a.tab≤c) (deg : Nat)
    (pass : UniformPrice price C) (sc : Scalars P) (legal : u.Legal) (even : u.m%2=0) (big : 4≤u.m) :
    ∃ (D : Job F P) (w y : Ctrl F P) (prior : PortRosterBootPC.Ready a.tab price D w)
      (b : Cycle F P) (pre n : Nat), D.u=u ∧ D.sc=sc ∧ pre≤(C+3220)*(u.m*(64*u.n)*(64*u.n)) ∧
      n≤period a c deg u.n+(fee prior 16 + (charge a.tab D (log prior) b.ledger+rootsFee D.u.n+2)) ∧
      Segment (step (body a price reject ret (middle a price
        (prefixCode a price same cross right)) gap tail) sc u) u.start y (n+pre) ∧
      ∃ l r, Reached prior b y l r same cross ∧ PortEpoch.Complete D b := by
  let code := middle a price (prefixCode a price same cross right)
  obtain ⟨suffix,eq⟩ := PortTracked.first a price reject ret code gap tail
  obtain ⟨_,h,y,i,p,lim,pc,b⟩ := fullTracked a.tab price C suffix sc legal even big pass
  unfold debit at eq
  rw [←eq] at p
  let D := fromResume a.tab h legal even
  have st : PortTracked.Start a.tab price D y := start rfl pc b
  obtain ⟨w,v,prior,b₁,j,firstSeg,pay,selected⟩ :=
    firstCharts a reject ret same cross right gap tail rfl wide hc deg st
  exact ⟨D,w,v,prior,b₁,i,j,rfl,rfl,lim,pay,join p firstSeg,selected⟩

#print axioms firstCharts

#print axioms rawCharts
end PortAtlasPC
namespace PortAtlas

end PortAtlas
