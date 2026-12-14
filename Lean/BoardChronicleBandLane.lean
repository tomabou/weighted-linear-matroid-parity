import BoardChronicleCapHeat
import BoardChronicleWind
import PortChartRecutFinish
import PortEpochHotPaid
namespace PortEpoch.Later
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortChart.Exit
open PortBill (physical)
open ForestLine.Executable (Desk)
open TensorBlocks (Table)
open PortRoster (Roster)
open PortPivot (Bid)
open PortPrefix (Book)
open FiveStore (Store)
open PortChart.Exit.RoundState.Rotor (Sheet Ready)
open PortChart.Exit.SignedSweep (populateVia populatedVia Flags)
open PortChart.Exit.Sweeper (Realized)
open PortOwnerView (View)
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {V : Book F P} {t : Table} {x : Ctrl F P}


open PortChart.Exit.SignedSweep (ring ringFee Pulse)
open PortChart.Exit.RoundState.Rotor (Tracked)
open PortOuterDebit (put)
open BoardCalendar (Sample Log)
open ParityGuard (Closed)
open ParityPrice (Lex)
open PortChart.Exit.Reopen (bud)
variable {y z : Ctrl F P} {δ : Lex P} {e : Store F} {D : Job F P}
  {d : PortLedger.Record} {g : Awake t sc u V x}

open StencilPort (header)
open PortChart.Exit.SignedSweep (Observed runView)
open PortCue (sweptBook)
open PortOwnerView (reshape)
variable {label : Nat→Nat}

open PortChart.Exit.Chronicle (Cash Tail Journal)
open PortPrefix (Extends size diff spent)
open RoundState.Rotor (Debit)
variable {l:Log F P} {pts:List (Sample F P)}


open Selection (Owned Index)
open PortOwnerView (Fence Cached)
open PortGauge.Reroll (control controlEq)
open PortGauge.Trim.Yard (roof fence gap endBox facts vault)
open PortGauge.Trim.Yard.Files (zeroCell priceAt)
open PortEpoch.Physical.Reader.Clean (Available stripe Dense)
open PortFreshBank (Stored Loaded)
variable {xs:List Nat}

open PortChart.Exit.Chronicle (tileRequest dust AllChildren AllSeats Finished)
open PortChart.Exit.Station (forgetKey)
open PortController (grand)
open Physical.Reader (Valid)
open Selection (Secure)
variable {i k:Nat} {o:Ctrl F P} {ys:List Nat} {p:Pocket F P} {E:PortLedger.Record}
  {q:AwakeToll g y z e δ}

open PortOwnerView.Arm (Parcel stable depart)
open PortOwnerView.Machine (Posted release)
open PortEpoch.Physical.Door (listCmd listFee ListFrame Tableau listRun)


open Selection (SetDown)
open PortController (step)
variable {full:Program} {a:Nat} {w o₁:Ctrl F P} {ask:Nat→Bool}


open PortOwnerView.Arm hiding stripe
open PortSeat (Locked)
open PortGauge.Trim.Yard.Files.Repair.Rise (Slotted)


open PortBatchArchive (Banks)
open ForestLine.Executable (Frontline)


open PortEpoch.Physical.Door (Ticket)
open PortChart.Exit.Doorway (Staged Sites sites)
open Selection (Band)
open PortOwnerView (Paired)



open PortEpoch.Physical
open PortEpoch.Physical.Door (locker)
open PortScanArena (Arena mark)
open PortRoster (Shows)
open PortDeep (priced)
open RollKernel (Recipe)
variable {v m:Ctrl F P} {s₁:Store F} {ticks:List Ticket} {K:Nat}


open RebuildRetire (retired)
open PortEpoch.Physical.Schur (retireRoster)
open PortSeat (Locator)
open PortOwnerView (Floor)
open PortChart.Exit.Chronicle (reward Birth FullSeat)
open BoardCalendar (conduit)
open BoardWalk (Legs)
open ForestLine.Executable (Fork)
open PortEpoch.Physical.Door (Stamp)
open PortEpoch.Physical.Recut (Held shrinkHeatRun shrinkHeat shrinkFee)
variable {v₁ z₁:Ctrl F P} {j:Nat} {bill:List Nat} {r:ReleaseSite q l o d i ys k p E}
set_option maxHeartbeats 6000000
set_option maxRecDepth 11000

open PortEpoch.Physical.Recut (finishCmd)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortBill (cost rent)
open PortDispatchSteps (total)
open PortResidual (tariff)
open FiveBound (width)
open Selection (margin)
variable {fuel deg extra lag visits:Nat}

def laneCmd (A:Recipe .rect (2*K) (4*K+1)) :=
  (restoreCmd A ;;ₚ warm A.tab) ;;ₚ finishCmd A

theorem Numbered.lane (h:Numbered q l o d i ys k p E)
    (prior:Band g d label pts l (i::ys)) (legal:u.Legal) (wide:128≤header t)
    (A:Recipe .rect (2*K) (4*K+1)) (eq:t=A.tab)
    (extra deg:Nat) (room:hotThreshold A extra≤total A fuel)
    (test:∀j∈g.X.book.cs,ask j=true↔Child g.X.book j k)
    (loc:Locator v u.n g.R) (priorPanel:Banded q w k (i::ys) ask)
    (st:PortChart.Exit.Doorway.Staged t u g.R w v e g.r g.X.pre.line g.X.book g.X.routes g.X.pages
      (q.reloaded.d.bump δ) g.ds g.num g.past δ k ticks)
    (before:lag≤margin t*(physical u.n*width u.n)+(tollFee t u.n g.X+(1320*physical u.n+92)+3))
    (visitPay:visits≤DensePair.fee u.n+(1328*physical u.n+
      listFee u.n (g.X.book.cs.reverse.filter ask).length)+
      PortChart.Exit.Doorway.bill t u.n (g.X.book.cs.reverse.filter ask).length
        (tileRequest u g.X.pre.line g.X.book g.X.routes g.X.pages k).units.length ticks.length) :
    ∃W last n,∃(next:Awake t sc u W last),∃tag,
      Band next E tag (pts++[q.timer l]) p.result.log (remains p.result.spent i ys) ∧
      Account u.n W ∧ Extends V W ∧ PortPrefix.size V<PortPrefix.size W ∧
      next.current.deficit=g.current.deficit ∧
      Runs sc u (laneCmd A) v last n ∧
      visits+lag+n+1≤cost (diff (spent u.n W) (spent u.n V)) (tariff A fuel deg u.n) := by
  subst t
  obtain ⟨v₁,z₁,s₁,j,bill,prefix₁,h₁⟩:=h.recover prior legal wide A rfl loc priorPanel st
  obtain ⟨once,seats,seen,m,core,ready⟩:=h₁.heat prior wide ask ticks
  obtain ⟨fr,ms,pool,path,src,dst,raw,ds,app,tree,apart,mir,⟨storage,lib⟩,fresh,actual,
    hot,stamp,frame,flags⟩:=ready
  obtain ⟨ext,more,resets⟩:=q.priorBook l k ask j ticks bill (dropped g k) src dst
  have small:=h.queue.stock.room i List.mem_cons_self
  obtain ⟨last,W,s',e₀,tail,res,supp,e₁,inner,latch⟩:=
    Recut.Held.finish A frame flags stamp prior.area app tree apart mir lib small
      h.queue.stock.once fresh wide actual h.coldCost hot ext more resets
  obtain ⟨_,_,rows,count⟩:=st.trace
  obtain ⟨next,tag,b,acc,growth,strict,same⟩:=h.reside prior legal test count once seats supp res
  obtain ⟨_,_,paid,post,up,_⟩:=h.deposited legal test count once seats supp
  have charge:=q.fusedPay l A extra deg rfl room legal post up
    (keys:=g.X.book.cs.reverse.filter ask) (ticks:=ticks) (rr:=g.r)
    (X:=g.X.pre.line) (w:=g.X.book) (k:=k) (owners:=bill) paid latch before seen
  have n:=g.file.bank.space.nonzero
  exact ⟨W,last,_,next,tag,b,acc,growth,strict,same,(prefix₁.seq core).seq tail,by omega⟩

#print axioms Numbered.lane
end PortEpoch.Later

