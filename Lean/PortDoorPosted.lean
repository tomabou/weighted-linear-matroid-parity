import PortDoorFiles
import PortChartRecutFrames
import PortChartGaugeRiseBorn
import PortOwnerAdjoin
import PortEpochBounds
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

open PortGrowth (Trail fixed place)
open PortSeat (Locator)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files.Repair (Registry)
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

open PortChart.Exit (Books area)
open PortChart.Exit.Reopen.Gauge.Stack (extend birth)
open PortSeat (Locked)
open PortGauge.Trim.Yard.Files (Home)
open PortGauge.Trim.Yard.Files.Repair (Ready Safe Mirror)
open PortGauge.Trim.Yard.Files.Repair.Rise (nextSlot history Slotted)
open PortOwnerView (Cached)
variable {w:Books P} {routes:Nat→List Nat} {f:Frontline F P} {addr past:Nat→Nat}
  {V:PortPrefix.Book F P}
local notation "W₁" => w.folder f.desk c (2*k) (2*k+1)
local notation "D₁" => aliasAfter f.desk d c k
local notation "T₁" => Response.fuse.next d c (2*k+1) ds
local notation "V₁" => vault u.n R
local notation "N₁" => physical u.n

/-- The entire durable update after the rank and masks have been physically committed. -/
def append (t:Table) := PortGauge.Trim.Yard.Files.Repair.Rise.cmd t ;;ₚ PortOwnerView.Machine.adjoin t

structure Appended (t:Table) (u:Input F P) (R:Nat) (y z:Ctrl F P) (s₂:Store F)
    (rr:Roster) (f:Frontline F P) (d:Desk F P) (ds:Nat→Option Nat)
    (w:Books P) (c:Cutout) (k:Nat) (routes:Nat→List Nat) (addr past:Nat→Nat):Prop where
  ready:PortGauge.Trim.Yard.Files.Repair.Ready t u R z s₂ (placed rr f.desk d c k) (w.folder f.desk c (2*k) (2*k+1))
      (aliasAfter f.desk d c k) (Response.fuse.next d c (2*k+1) ds)
      (nextSlot u.n k w addr) (history w past)
  cached:Cached z (physical u.n) R (vault u.n R) (w.folder f.desk c (2*k) (2*k+1))
  signed:PortShadow.Signed u.n R z (aliasAfter f.desk d c k) (w.folder f.desk c (2*k) (2*k+1))
  deep:PortDeep.Exact u.n R z (aliasAfter f.desk d c k) (w.folder f.desk c (2*k) (2*k+1))
  locked:Locked z u.n R (w.folder f.desk c (2*k) (2*k+1)) (extend f.desk w c routes)
  loc:Locator z u.n R
  slotted:Slotted u.n (w.folder f.desk c (2*k) (2*k+1)) (nextSlot u.n k w addr)
  lower:∀i,header t≤i→i<R+298*physical u.n→z.index i=y.index i
  upper:∀i,vault u.n R+3*(physical u.n*physical u.n)≤i→
      i<vault u.n R+6*(physical u.n*physical u.n) ∨ vault u.n R+8*(physical u.n*physical u.n)≤i→
      z.index i=y.index i
  val:∀i,i<vault u.n R ∨ vault u.n R+8*physical u.n≤i→z.value i=y.value i
  field:z.field=y.field
  res:z.result=y.result

variable (p₁:Appended t u R y z s₂ rr f d ds w c k routes addr past)
include p₁

theorem Appended.strips (i:Nat) (low:R+32*N₁≤i) (high:i<R+56*N₁):
    z.index i=y.index i:=by
  have h:=(PortEpoch.Physical.Reader.zone p₁.ready.plan).lo
  have a:=PortEpoch.Physical.Reader.zone p₁.ready.plan
  have x:=a.room
  have b:=a.roster
  have d:=a.pool
  have e:=a.start
  exact p₁.lower i (by omega) (by omega)

theorem Appended.pool (i:Nat) (low:PortFreshBank.base t u≤i) (high:i<top t u):
    z.index i=y.index i:=by
  have a:=PortEpoch.Physical.Reader.zone p₁.ready.plan
  have h:=a.lo
  have x:=a.room
  have b:=a.roster
  have e:=a.start
  unfold PortFreshBank.base at low
  exact p₁.lower i (by omega) (by omega)

theorem Appended.ctrl (i:Nat) (low:PortGauge.Reroll.control t u.n≤i)
    (high:i≤PortGauge.Reroll.control t u.n+17):z.index i=y.index i:=by
  have a:=PortEpoch.Physical.Reader.zone p₁.ready.plan
  have h:=a.lo
  have x:=a.room
  have b:=a.roster
  have d:=a.pool
  have e:=a.page
  have l:=a.slots
  have n:=p₁.ready.bank.space.nonzero
  exact p₁.lower i (by omega) (by omega)

#print axioms Appended.strips
#print axioms Appended.pool
#print axioms Appended.ctrl
end PortEpoch.Physical.Recut
