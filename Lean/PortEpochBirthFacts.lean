import PortEpochBirthFlags
import PortEpochBirthLedger
import BoardChronicleMirrorFold

namespace PortEpoch.Later.Selection
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key read
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open PortRole (bank Words)
open PeelArray (Block)
open PortScanTariff (packet)
open PortZero
open PortStrips
open PortRefresh (Plan Prices Filled)
open PortOwnerView (AwakeView)
open PortPrefix (Book)
open PortRoster (Roster)
open FiveStore (Store eval)
open FiveBound (width)
open ParityGuard (Role covered)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y z v : Ctrl F P} {t : Table}
  {i j k n A B T R p X Y d₀ : Nat} {xs ys zs : List Nat} {a d : Desk F P}
  {V : Book F P} {s : Store F} {r : Roster} {ms ds : Nat→Option Nat}


open PortScanArena (Arena Protected mark)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (priceAt rootCell)
open PortChart.Exit (Books)
open PortArm.Donor (Tagged)
open PortRefresh (queue heap)
open PortDeadlineMerge (key)
variable {num past : Nat→Nat} {w : Books P}

open PortController (step program join)
open PortSplitPC (chunk)
variable {full start p₀ : Program} {quiet pi pp cross lag : Nat} {c : Cmd} {d₁:Check}
open PortOwnerView (Cached Fence)
open PortLedger (Record)
open BoardCalendar (Sample Log)
variable {E:Record} {label:Nat→Nat} {pts:List (Sample F P)} {l:Log F P}
  {g:Awake t sc u V x} {W:Book F P}
open RollKernel (Recipe)
open PortTracked (body)
variable {K fuel deg extra reject ret final : Nat} {price:Cmd} {mid gap tail site piStart crossStart:Program}
  {a₀:Recipe .rect (2*K) (4*K+1)}
open PortChart.Exit.Chronicle (command)
open PortEpoch.Physical.Recut (routine routineFee observed Printed ordinaryRun)
open PortClockShift (pair)
open ForestLine.Executable (Frontline Cutout)
variable {D:Record} {label':Nat→Nat} {f:Frontline F P} {cut:Cutout} {s₁ s₂:Store F} {p₁ p₂:Nat}

open PortChart.Exit (latch)
open PortEpoch.Physical.Recut (Appended Bundle Inputs aliasAfter placed ordinary)
open PortChart.Exit.Reopen.Gauge.Stack (extend)
open PortGauge.Trim.Yard.Files.Repair.Rise (nextSlot history)
open PortGauge.Reroll (control)
open PortEpoch.Physical.Reader.Clean (Available stripe)
open PortSeat (Locked Locator)
variable {b:ParityUnits.Units f.desk.s.g Nat} {q:Nat} {routes:Nat→List Nat}

open PortChart.Exit.Reopen (Shell bud)
open PortChart.Exit (Mirror)
open PortChart.Exit.RoundState.Rotor (Sheet)
open PortEpoch.Physical.Recut (Earlier)
open PortEpoch.Physical.Door (Stamp)
open PortChart.Exit.SignedSweep (Flags)
open PortFreshBank (Stored)
open PortClockShift (pair)
local notation "Fork" => g.X.line.desk.indexedFork i j
local notation "Next" => g.X.fuse i j (2*k) (2*k+1)
local notation "New" => g.X.book.folder g.X.line.desk Fork (2*k) (2*k+1)
local notation "Now" => latch g.X.line Fork (2*k) (2*k+1)
local notation "Alias" => aliasAfter g.X.line.desk g.d Fork k
local notation "Bill" => Physical.Recut.note V u.n g.s g.X.line.desk g.d g.ds Fork k p q

theorem shapeAfter {H:Sheet F P} (ready:PortChart.Exit.RoundState.Rotor.Ready sc u H) :
    Shell u H.line.desk.shelf H.book :=by
  have a:=ready.state.mounted
  exact ⟨a.st.armed.ready.table,a.st.escrow.layout,a.stock.cab.top,a.st.escrow.own,a.st.escrow.real⟩

/-- Both the computational wake-up and the audit record use the same
    physical tip/bud allocation, not the desk's current vacant bound. -/
structure Credit (g:Awake t sc u V x) (i j k:Nat) : Prop where
  ready : PortChart.Exit.RoundState.Rotor.Ready sc u (g.X.fuse i j (2*k) (2*k+1))
  mirror : Mirror (g.X.fuse i j (2*k) (2*k+1)).line (g.X.fuse i j (2*k) (2*k+1)).book
    (g.X.fuse i j (2*k) (2*k+1)).routes
  basis : (g.X.fuse i j (2*k) (2*k+1)).line.desk.shelf.B=g.X.line.desk.shelf.B
  line : (g.X.fuse i j (2*k) (2*k+1)).line=latch g.X.line
    (g.X.line.desk.indexedFork i j) (2*k) (2*k+1)
  book : (g.X.fuse i j (2*k) (2*k+1)).book=g.X.book.folder g.X.line.desk
    (g.X.line.desk.indexedFork i j) (2*k) (2*k+1)
  routes : (g.X.fuse i j (2*k) (2*k+1)).routes=extend g.X.line.desk g.X.book
    (g.X.line.desk.indexedFork i j) g.X.routes

theorem credit (h:Secure g E label pts l (k::xs))
    (hit:g.X.line.desk.meet=some (i,j))
    (same:g.X.line.desk.ancestorAt i=g.X.line.desk.ancestorAt j)
    (act:command g.X.line i j=.fuse) :
    Credit g i j k :=by
  obtain ⟨_,inp⟩:=ordinary g h.toResources h.deep hit same
  obtain ⟨_,pay⟩:=g.ready.joined h.paid.active hit same inp.fresh
  obtain ⟨line,book⟩:=receiptBasis g act k
  refine ⟨pay.after,g.mirror.fuseAt g.ready.state.mounted.st hit same inp.fresh,
    pay.basis,line,book,?_⟩
  change PortChart.Exit.Reopen.Gauge.Stack.update g.X.line g.X.book g.X.routes=_
  rw [PortChart.Exit.Reopen.Gauge.Stack.update,hit]

theorem Credit.shell (h:Credit g i j k) : Shell u (Now).desk.shelf New :=by
  rw [←h.line,←h.book]
  exact shapeAfter h.ready

theorem Credit.buds (h:Credit g i j k)
    (view:AwakeView (Now).desk d (Now).mark ds)
    (pin:Plan t u R y r d) :
    ∀j∈(New).cs,bud New j<physical u.n:=by
  rw [←h.line] at view
  rw [←h.book]
  have axes:∀i∈(Next).line.desk.shelf.axes,i<physical u.n:=by
    rw [←view.shelf];exact pin.bound
  intro v m
  obtain ⟨a,b⟩:=h.ready.state.mounted.st.escrow.toNetwork.axes m
  unfold bud;split
  · exact axes _ b
  exact axes _ a

#print axioms credit
#print axioms Credit.buds
end PortEpoch.Later.Selection

