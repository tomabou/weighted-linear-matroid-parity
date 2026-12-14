import PortChartRecutInputs
import PortEpochResources
namespace PortEpoch.Physical.Recut
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open FiveBound (width)
open RollKernel (Recipe)
open RollCode (pack)
open StencilPort (header)
open StencilStartup (directory)
open PortScanArena (lift liftRun Arena limit mark)
open TensorBlocks (Table)
open FiveStore (Store eval)
open PortClip (Live)
open PortFreshBank (top)
open ForestLine.Executable (Desk Book Frontline Cutout trim Fork Shelf)
open ParitySenderTrack (Way start finish)
open PortOwnerView (AwakeView)
open PortArm (Directory Marked)
open PortArm.Stack (Journey Rise Sound Result)
open ParityUnits (Units)
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t : Table} {u : Input F P} {x y z : Ctrl F P}
  {N T R r k i j p q t₀ b₀ : Nat} {s s₁ s₂ : Store F}
  {a d : Desk F P} {ms ds:Nat→Option Nat} {b : Units a.s.g Nat}
  {c:Cutout} {xs ys zs:List Nat} {sc:Scalars P}

open PortRoster (Roster Encoded Shows)
open PortFreshBank (Space Stored)
open PortScanArena (Masked Protected Guard)
open PortArm.Donor (Tagged Parcel)
open PortClip (BatchFrame)
open ForestLine.Executable.Desk (Response)
variable {rr:Roster} {K:Nat} {A : Recipe .rect (2*K) (4*K+1)}

open PortSeat (Hooks Locked handle depot)
open PortGauge.Trim.Yard (vault)
open PortSwing (setupRun stripeRun nextBit plusRun)
open PortRole (Words Same bank)
open PortScrub (atStep atRun)
open PortChart.Replay (hop)
open PortArm (slot owner)
open PortClockShift (code)
open PortChart.Exit (Books)
variable {l m n e h S : Nat} {w:Books P} {routes:Nat→List Nat}



variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
open PortRole (CutSafe recut locateBothRun SetUp sweepRun clippedBound)
open PortArm (address addressRun room)

open PortDeep (Sprouted sprout)
open PortShadow (Signed)
open PortRefresh (Prices Freshened installPrices Plan)
open PortLaunch.Records (ptr)
open PortOwnerView (reshape)
open PortScanArena (location)

open PortChart.Exit.Sweeper (Match)
open PortChart.Exit.Sweeper.Evict (Stable Trace paired)
open PortClipVacant (Zero)
open PortOwnership (Owned)
open PortEpoch.Physical.Door (Stamp)
open PortChart.Exit (latch Turnstile)
variable {f:Frontline F P} {U:Units f.desk.s.g Nat} {V:PortPrefix.Book F P}

open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortGauge.Trim.Yard.Files (rootCell)
open PortSeat (Locator table)
open PortGrowth (Trail fixed place)
variable {cur:Nat}

open PortEpoch.Later (Resources Awake)
open BoardCalendar (Sample Log)
open PortLedger (Record)
variable {E:Record} {label:Nat→Nat} {pts:List (Sample F P)} {L:Log F P}

theorem ordinary (g:Awake t sc u V x) (stock:Resources g E label pts L (k::xs))
    (deep:PortDeep.Exact u.n g.R x g.X.line.desk g.X.book)
    (hit:g.X.line.desk.meet=some (i,j))
    (same:g.X.line.desk.ancestorAt i=g.X.line.desk.ancestorAt j) :
    Bundle g.X.line.desk g.d g.X.line.mark g.ds g.ready.state.mounted.st.armed.ready.live.family
      i j (g.X.line.desk.indexedFork i j) ∧
    Inputs t u g.R g.X.line g.d g.ds g.X.book (g.X.line.desk.indexedFork i j)
      k x g.s g.r xs g.X.book.cs.length V := by
  have a:=g.ready.state.mounted
  have h:=a.st
  have ready:=h.armed.ready
  have live:=ready.live
  have tree:=live.forkRead hit same
  obtain ⟨r,stem⟩:=h.plain.normal live tree (live.found hit).2.2
  have app:Turnstile sc u g.X.line g.X.book:=
    ⟨live.unsealed,ready.side,ready.table,ready.active,ready.rest,h.armed.quiet,
      h.escrow,h.shield,h.ports,h.plain,a.free,a.stock⟩
  have o:Bundle g.X.line.desk g.d g.X.line.mark g.ds live.family i j
      (g.X.line.desk.indexedFork i j):=⟨g.view,tree,rfl,fun on=>live.live on⟩
  have before:Stamp u g.X.line V g.s (k::xs):=⟨g.prior,g.old,stock.present,stock.claims,stock.zero⟩
  have signed:Signed u.n g.R x g.X.line.desk g.X.book:=by
    intro i mi
    exact g.signed i (by rw [g.view.shelf];exact mi)
  have fr:=(stock.stock.stock.toReady.fresh (g.X.line.desk.indexedFork i j)).1
  rw [stock.paid.same] at fr
  exact ⟨o,o.inputs app rfl g.mirror g.ready.state.prior.main g.file.plan g.file.live
      stock.stock.stored g.file.tags g.file.reg g.loc g.locked.content signed deep before
      (stock.stock.stock.room _ List.mem_cons_self) stock.stock.stock.once stem fr⟩

theorem ordinaryRun (A:Recipe .rect (2*K) (4*K+1)) (g:Awake A.tab sc u V x)
    (stock:Resources g E label pts L (k::xs))
    (deep:PortDeep.Exact u.n g.R x g.X.line.desk g.X.book)
    (hit:g.X.line.desk.meet=some (i,j))
    (same:g.X.line.desk.ancestorAt i=g.X.line.desk.ancestorAt j)
    (wide:128≤header A.tab) (win:(x.index 106,x.index 107)=(i,j)) :
    ∃y s₁ s₂ r q,Runs sc u (routine A false) x y
      (routineFee A u.n (observed g.d g.ds (g.X.line.desk.indexedFork i j) (physical u.n)).length r q) ∧
      Printed A.tab u g.R g.X.line g.d g.ds g.X.book (g.X.line.desk.indexedFork i j) k
        x y g.s s₁ s₂ g.r xs r q V := by
  obtain ⟨o,p⟩:=ordinary g stock deep hit same
  exact o.routineRun A sc false p wide win

#print axioms ordinary
#print axioms ordinaryRun
end PortEpoch.Physical.Recut
