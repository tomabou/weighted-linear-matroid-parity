import BoardChronicleBandHot
import BoardChronicleSetDown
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


open PortChart.Exit.RoundState.Rotor (Sheet)
open PortEpoch.Physical.Reader.Clean (Available stripe)
open PortGauge.Reroll (control controlEq)
open ParityPrice (Lex)
open PortPrefix (size diff spent)
open PortBill (cost)
open PortResidual (tariff)
open PortDispatchSteps (total)
variable {o:Ctrl F P} {δ:Lex P} {D:Job F P} {hot:Nat}

open PortPrefix (Extends)
variable {h : Nat} {site₀ : Program} {cmd:Cmd}
theorem emission (g:Awake a₀.tab sc u V x) (after:Awake a₀.tab sc u W y)
    (proof:Band after E label pts l xs) (acc:Account u.n W)
    (ext:Extends V W) (strict:size V<size W)
    (same:after.current.deficit=g.current.deficit)
    (wide:128≤header a₀.tab) (legal:u.Legal)
    (before:Segment (step (body a₀ price reject ret mid gap tail) sc u) x z lag)
    (site:SetDown (follow cmd.emit (fun _=>[Inst.jump (addr start)]))
      (body a₀ price reject ret mid gap tail) h)
    (entry:z.pc=h) (run:Runs sc u cmd z y j)
    (bound:lag+j+1≤cost (diff (spent u.n W) (spent u.n V)) (tariff a₀ fuel deg u.n)):
    FreshMove a₀ price reject ret mid gap tail true site₀ final fuel deg extra
      (BandRunning a₀.tab sc u start) g.current:=by
  obtain ⟨first,second⟩:=site.split
  obtain ⟨k,p,cap⟩:=first.invoke entry run
  have endStep:=second.done sc u
    (show (jump y (h+(cmd.emit h).length)).pc=h+(cmd.emit h).length from rfl)
  have f:=Frame.jump a₀.tab u after.R y (addr start)
  let q:=resume after wide f
  have ready:=f.band wide legal proof
  exact .tick acc ext strict (join (join before p) endStep)
    (by omega)
    q.current (.enter q ready rfl) q.pages same

#print axioms emission
end PortEpoch.Later.Selection
