import BoardChronicleBandLane
import BoardChronicleBandHot
import PortDoorEmission
import PortDoorVisit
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


set_option maxHeartbeats 6000000
set_option maxRecDepth 11500

def hotCode (a:Recipe .rect (2*K) (4*K+1)) (restart:Nat) : Nat→Program :=
  follow (ReleaseSite.visitCode a.tab)
    (follow (laneCmd a).emit (fun _=>[Inst.jump restart]))

theorem bandHotAt (a:Recipe .rect (2*K) (4*K+1)) (D:Job F P)
    (wide:128≤header a.tab) (legal:D.u.Legal) (room:hotThreshold a extra≤total a fuel)
    (installed:SetDown (hotCode a (addr start)) (body a price reject ret mid gap tail) hot) :
    BandHot a D.sc D.u price reject ret mid gap tail site final fuel deg extra start hot wide := by
  intro V x y z v o lag E label pts l xs s δ g fr b h _ q pulse frame deep entry before quote
  obtain ⟨i,ys,k,p,d,eq,num⟩:=q.numbered h.toSecure wide pulse frame
  subst xs
  unfold hotCode at installed
  obtain ⟨first,second⟩:=installed.split
  obtain ⟨ask,m,j,ticks,way,pc,payment,askFor,loc,w,prior,st⟩:=
    num.visit h legal frame wide deep first entry
  obtain ⟨W,last,n,next,tag,alive,acc,ext,strict,same,run,paid⟩:=
    num.lane h legal wide a rfl extra deg room askFor loc prior st quote payment
  exact emission g next alive acc ext strict same wide legal (join before way) second pc run paid

#print axioms bandHotAt
end PortEpoch.Later.Selection

