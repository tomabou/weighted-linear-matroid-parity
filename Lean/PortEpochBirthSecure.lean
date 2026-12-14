import PortEpochBirthCommit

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

/-- The persistent state, not just the matrix and the clock, has
    advanced.  This is a real positive edit-length change even though
    we deliberately do not insert an extra receipt into the calendar. -/
theorem secureAfter (legal:u.Legal) (wide:128≤header t)
    (pre:Secure g E label pts l (k::xs))
    (hit:g.X.line.desk.meet=some (i,j))
    (same:g.X.line.desk.ancestorAt i=g.X.line.desk.ancestorAt j)
    (act:command g.X.line i j=.fuse)
    (out:RecutAt g i j k x y s₁ s₂ xs p q)
    (early:Earlier t u x y)
    (app:Appended t u g.R y z s₂ g.r g.X.line g.d g.ds g.X.book
      Fork k g.X.routes g.num g.past)
    (dr:Drift t u g.R z v)
    (board:Board t u g.R Alias v) :
    ∃ h:Awake t sc u Bill v, ∃ E' tag,
      Secure h E' tag pts (l.fold Fork (2*k) (2*k+1)) xs ∧ Account u.n Bill ∧
      PortPrefix.Extends V Bill ∧ PortPrefix.size V<PortPrefix.size Bill ∧
      h.X=Next ∧ h.current.deficit=g.current.deficit :=by
  obtain ⟨h,born,region,nums,_,empty,stored,cold,cache,exact₀,stamp⟩:=
    committed wide pre hit same act out early app dr board
  obtain ⟨E',tag,rec,stock,lim,paid,ext,grows,basis⟩:=
    booked legal pre hit same act p q h born
  refine ⟨h,E',tag,⟨⟨⟨rec,⟨h.file.plan.space,stored,stock⟩,stamp.zero,?_,stamp.present,
    stamp.claims,?_,empty,cold,lim⟩,cache⟩,exact₀⟩,paid,ext,grows,born,?_⟩
  · rw [born,nums,(credit pre hit same act).book]
    exact app.slotted
  · rw [region];exact pre.area
  unfold Survey.deficit
  exact congrArg (fun B=>ParityDefect.defect B (PortChart.Exit.graph u)) basis

#print axioms secureAfter
end PortEpoch.Later.Selection
