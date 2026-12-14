import PortEpochSelectCache
import BoardChronicleStockRouse
/-! The selected positive-idle branch executes the actual wake, debits
one genuine instant, and returns to the common dispatch address. -/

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

theorem riseAt (g:Awake a₀.tab sc u V x)
    (p : Owned g E label pts l xs)
    (legal:u.Legal) (wide:128≤header a₀.tab)
    (enough:margin a₀.tab+31340 ≤ PortDispatchSteps.total a₀ fuel)
    (installed:PortReplayAt.Installed (body a₀ price reject ret mid gap tail)
         (PortRouse.cmd a₀.tab) piStart (addr start))
    (lead:Segment (step (body a₀ price reject ret mid gap tail) sc u) x y lag)
    (fee₀:lag≤fee a₀.tab u.n) (fr:Frame a₀.tab u g.R x y)
    (no:g.X.line.desk.meet=none) (disc:g.X.line.desk.discover=some (i,j))
    (pair:PortClockShift.pair y=(i,j)) (pc:y.pc=addr piStart) :
    FreshMove a₀ price reject ret mid gap tail true site final fuel deg extra
      (Running a₀.tab sc u start) g.current := by
  let b:=resume g wide fr
  have own:Owned b E label pts l xs:=fr.owned wide legal p
  obtain ⟨z,lbl,h,run,acc,ext,strict,gain,next,same,eq,duplex,ar,_,_,_⟩:=
     own.toResources.rouseFull no disc wide pair legal
  have cache : Index h := by
    refine transferred own.cache ?_ ar ?_ ?_ ?_
    · intro i a d; have :=b.file.bank.space.nonzero
      exact duplex.keep _ (by omega) (by unfold mark;omega) (by unfold bank;omega)
    · rw [eq];rfl
    · rw [eq];rfl
    · rw [eq];rfl 
  obtain ⟨j,seg,cap⟩:=PortReplayAt.invoke installed pc run
  have f:=Frame.jump a₀.tab u h.R z (addr start)
  let q:=resume h wide f
  have r:=f.owned (g:=h) wide legal (show Owned h E lbl _ _ xs from ⟨next,cache⟩)
  have paid:=PortRouse.funded a₀ g.strips.pos ext gain enough deg
  have p₀:=fund a₀.tab g.strips.pos
  exact .tick acc ext strict (join lead seg) (by omega) q.current
      (.enter q r rfl) q.pages same

#print axioms riseAt
end PortEpoch.Later.Selection
