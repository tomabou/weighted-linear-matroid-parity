import PortEpochSelectRoot
/-! Same-ancestor versus cross-root test directly from the selected labels.
Only ix10..27 change. No stack alias or mask reconstruction required. -/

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

open PortChart.Replay (Untouched jumped hop hopRun)
open PortArm (slot owner pointer Directory)
open PortArm.Stack (Rise journey)
variable {N : Nat}

def roots (t : Table) := PortArm.address t ;;ₚ both

theorem rootRun (g : Awake t sc u V x) (wide : 128≤header t)
    (pair : PortClockShift.pair x=(i,j)) (hit : g.X.line.desk.meet=some (i,j)) :
    ∃ y, Runs sc u (roots t) x y (446*physical u.n+81) ∧
      Frame t u g.R x y ∧ PortClockShift.pair y=(i,j) ∧
      y.index 18=(if g.X.line.desk.ancestorAt i=g.X.line.desk.ancestorAt j then 1 else 0) := by
  have p:=g.file.plan
  obtain ⟨b,e,f,l⟩:=PortArm.addressRun sc p.space p.arena p.size
  have lo:=(p.geo wide).2.2.2
  have low:27<mark u.n g.R:=by unfold mark;omega
  have ptr:b.index 12=mark u.n g.R:=by simpa [PortArm.slot] using l.ptr
  have two : PortClockShift.pair b=(i,j):=by
    rw [PortClockShift.pair,f.keep 106 (by decide),f.keep 107 (by decide)];exact pair
  have dir:=p.dir.copy (y:=b) (fun _ a _=>f.keep _ (by omega))
  obtain ⟨y,q,a,k⟩:=bothRun u (show 25<mark u.n g.R by omega) (logical g).1 g.view dir (fun _ m=>g.axes m) ptr two hit
  refine ⟨y,(e.seq q).mono (by omega),Frame.fixed wide lo (fun _ m=>
    (a.same _ (by omega)).trans (f.keep _ (by omega))) (a.val.trans f.val)
      (a.field.trans f.field) (a.res.trans f.res),?_,k⟩
  rw [PortClockShift.pair,a.same 106 (by decide),a.same 107 (by decide)];exact two

theorem Frame.jump (t : Table) (u : Input F P) (R : Nat) (x : Ctrl F P) (pc : Nat) :
    Frame t u R x (ParityRectRun.jump x pc) :=
  ⟨⟨fun _ _ _ _=>rfl,fun _ _=>rfl,fun _ _ _=>rfl,rfl⟩,fun _ _ _ _=>rfl,fun _ _ _=>rfl⟩

theorem Frame.relocated (m:Frame t u R x y) (pc:Nat) :
    Frame t u R x (ParityRectRun.jump y pc) := m.join (Frame.jump _ _ _ _ _)

#print axioms rootRun
end PortEpoch.Later.Selection
