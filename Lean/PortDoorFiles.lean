import PortDoorSprig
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

open PortChart.Exit (area Books)
open PortChart.Exit.Reopen.Gauge.Stack (birth extend)
open PortSeat (Locked)
variable {w:Books P} {routes:Nat→List Nat}
variable (o:Bundle a d ms ds b i j c)
include o

theorem Bundle.region (tip p:Nat) : area d c tip p=area a c tip p := by
  unfold area
  rw [o.view.shelf]
  by_cases m:p∈a.shelf.axes
  · have h:=o.chord m
    unfold Recut.chord Book.activeKey at h
    simp only [h]
  simp [m]

theorem Bundle.dBirth : birth d c=birth a c:=by
  rw [birth,birth,o.view.shelf]
  apply List.filter_congr
  intro p m
  have h:=o.chord m
  unfold Recut.chord at h
  simp only [Book.keep,o.view.candidate,h,o.before,o.mouth]

theorem Bundle.dArchive {n:Nat} (old:PortGrowth.Archive x y n R k d c) :
    PortGrowth.Archive x y n R k a c:=by
  refine ⟨old.put,old.other,old.old,?_,?_⟩
  · intro p m
    rw [old.masks _ m,o.region]
  intro p m v
  rw [←o.dBirth]
  exact old.data _ m ((o.region _ _).trans v)

theorem Bundle.locks (old:PortGrowth.Archive x y u.n R k d c)
    (lock:Locked x u.n R w routes)
    (p:2*k+1<physical u.n) (fr:a.shelf.Fresh (a.tag c (2*k) (2*k+1)))
    (st:a.s.before c=some r) (bound:∀i∈a.shelf.axes,i<physical u.n)
    (e:a.shelf.D=w.ds.map Prod.fst ∧ a.shelf.E=w.ds.map Prod.snd) :
    Locked y u.n R (w.folder a c (2*k) (2*k+1)) (extend a w c routes) :=
  (o.dArchive old).carry lock p fr st bound e

#print axioms Bundle.region
#print axioms Bundle.dBirth
#print axioms Bundle.dArchive
#print axioms Bundle.locks
end PortEpoch.Physical.Recut
