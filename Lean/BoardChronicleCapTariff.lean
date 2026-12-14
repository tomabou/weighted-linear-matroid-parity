import BoardChronicleQuietPay
import BoardChronicleDoorPrice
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

open PortBill (cost rent)
open PortResidual (tariff)
open PortDispatchLedger (kernel)
open PortDispatchSteps (total)
open RollKernel (Recipe)
open FiveBound (width)
open Selection (margin)
variable {K fuel deg n extra : Nat} {a : Recipe .rect (2*K) (4*K+1)}


open PortEpoch.Physical
open PortEpoch.Physical.Door (Ticket)
open PhaseMachine (Bill)
variable {B:Bill} {U W:Book F P}

def hotThreshold (a:Recipe .rect (2*K) (4*K+1)) (extra:Nat) :=
  quietThreshold a extra + Door.pulseRate a + Door.stripeRate a.tab 1000000 +
    Recut.surcharge a + 5*StencilPivotBuild.factor a.tab + 1000000

theorem advancePrice (ext:Extends U W) (up:U.resets≤W.resets) (n:Nat) (V:Book F P) (b:Bill) :
    cost (diff (spent n U) (spent n V)) b ≤ cost (diff (spent n W) (spent n V)) b := by
  have steps:(spent n U).LE (spent n W) := by
    have jobs:FiveBill.touches U.log.edits≤FiveBill.touches W.log.edits:=PortPrefix.sum_more _ ext.edits
    have out:FiveScanCost.total U.log.outer≤FiveScanCost.total W.log.outer:=PortPrefix.sum_more _ ext.outer
    have inn:FiveScanCost.total U.log.inner≤FiveScanCost.total W.log.inner:=PortPrefix.sum_more _ ext.inner
    have read:=ext.reads.length_le
    have edit:=ext.edits.length_le
    have count:=Nat.mul_le_mul_left (physical n) (Nat.add_le_add ext.outer.length_le ext.inner.length_le)
    refine ⟨?_,PortPrefix.sum_more _ ext.edits,up,
      Nat.add_le_add (PortPrefix.sum_more _ ext.outer) (PortPrefix.sum_more _ ext.inner)⟩
    simp only [spent,PortPrefix.tab,PortBill.invoice,PortBill.visits];omega
  obtain ⟨c,h,d,e⟩:=PortPrefix.last (a:=spent n V) steps
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ c)
    (Nat.mul_le_mul_right _ h)) (Nat.mul_le_mul_right _ d)) (Nat.mul_le_mul_right _ e)

def hotExtras (t:Table) (n:Nat) :=
  5*StencilPivotBuild.firstFee t (width n)+1000000*physical n

theorem hotExtrasPay (t:Table) (hn:0<n) (scan:physical n≤B.scan) (S:Nat) :
    hotExtras t n ≤ (5*StencilPivotBuild.factor t+1000000)*cost B (rent n S) := by
  have fee:=StencilPivotBuild.charged t (show 0<physical n by unfold physical;omega)
    (FiveBound.width_pos hn)
  have charge:physical n*width n≤cost B (rent n S) := by
    have:=Nat.mul_le_mul_right (width n) scan
    simp only [cost,Bill.price,rent];omega
  have one:=Nat.mul_le_mul_left (StencilPivotBuild.factor t) charge
  have two:=Nat.le_trans (Nat.le_mul_of_pos_right (physical n) (FiveBound.width_pos hn)) charge
  unfold hotExtras;rw [Nat.add_mul,Nat.mul_assoc 5];omega

variable {e₀:Nat} {q:AwakeToll g y z e δ} {j i k:Nat}
  {keys owners:List Nat} {ticks:List Ticket} {rr:Roster}
  {X:ForestLine.Executable.Frontline F P} {w:Books P}

theorem AwakeToll.hotPay (q:AwakeToll g y z e δ) (l:Log F P)
    (a:Recipe .rect (2*K) (4*K+1)) (extra deg:Nat) (same:t=a.tab)
    (room:hotThreshold a extra≤total a fuel)
    (legal:u.Legal) (ext:Extends (q.post l) W) (up:V.resets+j≤W.resets)
    (scan:physical u.n+(Door.rail u keys ticks rr X w k owners).length+1≤
      (diff (spent u.n W) (spent u.n V)).scan)
    (latch:e₀≤Recut.surcharge a * cost (diff (spent u.n W) (spent u.n V))
      (rent u.n (kernel a u.n))) :
    margin t*(physical u.n*width u.n) + (tollFee t u.n g.X + (1320*physical u.n+92) + 3) +
    Door.pulseFee a u.n j +
    Door.stripeCost t u.n 1000000 keys.length ticks.length owners.length +
    e₀+hotExtras t u.n ≤
      cost (diff (spent u.n W) (spent u.n V)) (tariff a fuel deg u.n) := by
  have pos:=Nat.lt_of_lt_of_le legal.1 legal.2.1
  have prev:(q.post l).resets≤W.resets:=Nat.le_trans (Nat.le_add_right V.resets j) up
  have first:=Nat.le_trans (q.firstPay l a extra same)
    (Nat.mul_le_mul_left _ (advancePrice ext prev u.n V (rent u.n (kernel a u.n))))
  have pulse:=Door.pulseBound (B:=diff (spent u.n W) (spent u.n V)) (j:=j) a pos
    (by omega) (show j≤W.resets-V.resets by omega)
  have stripe:=Door.stripeBound (B:=diff (spent u.n W) (spent u.n V))
    (keys:=keys) (xs:=ticks) (rr:=rr) (X:=X) (w:=w) (k:=k) (owners:=owners) t 1000000 legal
    (by omega) (kernel a u.n)
  have add:=hotExtrasPay (B:=diff (spent u.n W) (spent u.n V)) t pos
    (by omega) (kernel a u.n)
  rw [tariff,PortFuel.scale]
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _
    (Nat.le_trans room (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))))
  unfold hotThreshold
  rw [←same,Nat.add_assoc (_+Recut.surcharge a),Nat.add_mul,Nat.add_mul _ (Recut.surcharge a),
    Nat.add_mul _ (Door.stripeRate t 1000000),Nat.add_mul _ (Door.pulseRate a)]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add first pulse)
    stripe) latch) add

#print axioms advancePrice
#print axioms hotExtrasPay
#print axioms AwakeToll.hotPay
end PortEpoch.Later
