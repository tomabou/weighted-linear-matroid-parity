import PortEpochBirthSecure
import PortDoorAppend
import PortChartRecutBill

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

open PortEpoch.Physical.Recut (ordinary pathFee toll)
open PortResidual (tariff)
open PortBill (cost)
open PortPrefix (size Extends diff spent)
variable {pre:Program} {g₀:Awake a₀.tab sc u V x}

/-- A single fixed PP body. The historical queue is only popped in
    routine, and the storage and strip repairs occur once per charge. -/
def signedPress (a:Recipe .rect (2*K) (4*K+1)) :=
  (press a ;;ₚ Physical.Recut.append a.tab) ;;ₚ mount a.tab

theorem advancePress (a:Recipe .rect (2*K) (4*K+1)) (g:Awake a.tab sc u V x)
    (legal:u.Legal) (wide:128≤header a.tab)
    (res:Secure g E label pts l (k::xs))
    (hit:g.X.line.desk.meet=some (i,j))
    (same:g.X.line.desk.ancestorAt i=g.X.line.desk.ancestorAt j)
    (act:command g.X.line i j=.fuse)
    (win:pair x=(i,j))
    (cap:toll a 5329 ≤ PortDispatchSteps.total a fuel) (deg:Nat)
    (limit:lag≤(margin a.tab+500)*(physical u.n*width u.n)) :
    ∃ (v:Ctrl F P) (j₀:Nat) (W:Book F P) (h:Awake a.tab sc u W v), ∃ E' tag,
      Runs sc u (signedPress a) x v j₀ ∧
      lag+j₀+1 ≤ cost (diff (spent u.n W) (spent u.n V)) (tariff a fuel deg u.n) ∧
      Secure h E' tag pts (l.fold (g.X.line.desk.indexedFork i j) (2*k) (2*k+1)) xs ∧
      Account u.n W ∧ Extends V W ∧ size V<size W ∧ h.X=g.X.fuse i j (2*k) (2*k+1) ∧ h.current.deficit=g.current.deficit :=by
  obtain ⟨s,y,s₁,s₂,p,q,run,fr,_,stored,out,early⟩:=pressHeaders legal wide res win hit same
  let g₁:=resume g wide fr
  have r:Secure g₁ E label pts l (k::xs):=fr.secure wide legal res
  obtain ⟨o,inp⟩:=ordinary g₁ r.toResources r.deep hit same
  have fit:=credit r hit same act
  obtain ⟨z,files,app⟩:=out.appendRun o sc inp wide (shapeAfter g₁.ready)
    fit.shell g₁.file.bank.toHome g₁.file.bank.keys g₁.locked r.slotted r.cache stored
  obtain ⟨v,mounted,dr,board⟩:=remount g₁ r hit same wide stored out app
  obtain ⟨h,E',tag,ok,paid,ext,grows,born,basis⟩:=
    secureAfter legal wide r hit same act out early app dr board
  refine ⟨v,_,_,h,E',tag,(run.seq files).seq mounted,?_,ok,paid,ext,grows,born,basis⟩
  obtain ⟨r₀,stem⟩:=inp.stem
  have more:5329*physical u.n≤5329*(physical u.n*width u.n):=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (FiveBound.width_pos g.strips.pos))
  have price:=out.funded (W:=Physical.Recut.note V u.n g.s g.X.line.desk g.d g.ds
    (g.X.line.desk.indexedFork i j) k p q) a g.strips.pos stem cap deg limit more rfl rfl
  unfold pathFee at price
  refine Nat.le_trans ?_ price
  unfold donors
  omega

#print axioms advancePress
end PortEpoch.Later.Selection
