import PortOwnerReader
import PortSeatAssignment
import PortChartGaugeRiseKeep
import PortOwnerRetain

set_option linter.deprecated false
/-! Transfer every untouched card, masked table, immutable hook stripe, and live door words through the reheader. -/
namespace PortOwnerView
open Lean.Grind ParityCode ParityPrice ParityMachine
open ForestLine.Executable (Book Desk Frontline Shelf)
open PortChart.Exit (Books Network)
open PortBill (physical)
open TensorBlocks (Table)
set_option maxHeartbeats 2400000
set_option maxRecDepth 5400
set_option linter.unusedSectionVars false
variable {F P : Type} {u : Input F P} {t : Table} {R N k i j l : Nat}
  {a d a₁ d₁ : Desk F P} {ms ds ms₁ ds₁ : Nat→Option Nat} {x y : Ctrl F P}
  {w v : Books P}


open PortChart hiding physical
open PortChart.Replay (hop hopRun jumped Untouched)
open PortGauge.Trim.Yard (runUp runUpRun vault)
open PortGauge.Trim.Yard.Files (rootCell)
open PortGauge.Trim.Yard.Files.Repair (Registry)
open PortScanArena (Arena)
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {z : Ctrl F P} {V H D C S M A B E L T n r : Nat}

namespace Arm

open BoardWalk (Legs)
open PeelArray (Block)
open PortArm (slot owner pointer Directory)
open PortArm.Donor (bank Tagged)
open ParityGuard (Role)
variable {xs : Legs} {g d₀ y₀ t₀ m o U J K Q W Y : Nat}

open PortChart.Exit.Reopen (bud tip)
variable {job : Page P}

open PortGauge.Trim.Yard.Files (Saved Home priceAt masks zeroCell)
open PortScanArena (mark)
open PortSeat (handle Hooks depot)
open PortChart.Exit.Reopen (headKey)
open PortChart.Exit.Station (forgetKey)
variable {p : Nat} {routes : Nat→List Nat} {owner₀ : Nat→Nat}

namespace Page

open PortSeat (Locked)
open PortGauge.Trim.Yard.Files.Repair.Rise (transfer)
variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

variable {f past : Nat→Nat}

variable (e : Frame n R x y) (pos : 0<n)
include e
theorem Frame.high (wide:64≤physical n) (i : Nat) (hi:R+296*physical n≤i) :
    y.index i=x.index i:=
  e.keep _ (by unfold Redirect.kept;omega) (.inr (by unfold PortRole.bank;omega))

theorem Frame.reg (a : Registry x (physical n) R V l) (wide:64≤physical n) :
    Registry y (physical n) R V l:=
  ⟨(e.high wide _ (by unfold rootCell;omega)).trans a.base,
    (e.high wide _ (by unfold rootCell;omega)).trans a.endAt⟩

theorem Frame.pointer (h : x.index (zeroCell R (physical n))=j) (wide:64≤physical n) :
    y.index (zeroCell R (physical n))=j:=
  (e.high wide _ (by unfold zeroCell;omega)).trans h

include pos
theorem Frame.banks (a : Home x n R (vault n R) w f past) :
    Home y n R (vault n R) w f past:=
  transfer a (fun i hi _=>e.full pos i hi) (fun j _ i _=>e.full pos _ (by unfold masks;omega))
    (fun i _ _=>congrFun e.val i)

theorem Frame.locked (a : Locked x n R w routes) (buds : ∀j∈w.cs,bud w j<physical n) :
    Locked y n R w routes:=by
  apply a.transfer buds
  · intro i lo _
    exact e.full pos _ (by unfold handle at lo;omega)
  intro i lo _
  exact e.full pos _ (by unfold depot at lo;omega)

theorem Frame.fence (i : Nat) (h : Fence (physical n) R (vault n R) i) :
    y.index i=x.index i:=by
  rcases h with l|l|l
  · exact e.high (by unfold physical;omega) _ (by unfold index at l;omega)
  · exact e.high (by unfold physical;omega) _ (by unfold index at l;omega)
  exact e.full pos _ (by omega)

theorem Frame.cache (a : Cached x (physical n) R (vault n R) w)
    (bound : ∀j∈w.cs,(w.link j).1<physical n) : Cached y (physical n) R (vault n R) w:=
  a.keep (by unfold physical;omega) bound (e.fence pos)

theorem Frame.floor (a : Floor x (physical n) R (vault n R) w)
    (bound : ∀j∈w.cs,(w.link j).1<physical n) : Floor y (physical n) R (vault n R) w:=
  a.keep bound (e.fence pos)

omit e pos in
theorem eraseLocked (a : Locked x n R w routes) :
    Locked x n R (forgetKey w k) routes:=
  ⟨fun j m=>a.content j (List.mem_of_mem_erase m),fun j m=>a.holds j (List.mem_of_mem_erase m)⟩

#print axioms Frame.locked
#print axioms Frame.cache
#print axioms Frame.banks

end Page

end Arm

end PortOwnerView

