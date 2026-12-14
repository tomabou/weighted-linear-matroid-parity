import PortChartSignedToll
import PortEpochJournaled

/-! The ordered physical timer writes to the charged outer journal. This
is the actual keeper used by the next epoch event, never a postulated
clock trace. -/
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
  {d : PortLedger.Record} {g : Live t sc u V x}

open StencilPort (header)
open PortChart.Exit.SignedSweep (Observed runView)
open PortCue (sweptBook)
open PortOwnerView (reshape)
variable {label : Nat→Nat}

open PortChart.Exit.Chronicle (Cash Tail Journal)
open PortPrefix (Extends size diff spent)
open RoundState.Rotor (Debit)
variable {l:Log F P} {pts:List (Sample F P)}

open PortBill (cost rent)
open PortResidual (tariff)
open PortDispatchLedger (kernel)
open PortDispatchSteps (total)
open RollKernel (Recipe)
open FiveBound (width)
variable {K fuel deg n extra : Nat} {a : Recipe .rect (2*K) (4*K+1)}

theorem chargeCapped (hn:0<n) (hc:threshold a extra≤fuel) (deg:Nat)
    {X:Sheet F P} {b:PhaseMachine.Bill} {prep:Nat}
    (price:prep≤(StencilShearLoop.factor a.tab+600)*(b.scan*width n))
    (reads:PortBill.physical n+FiveScan.reads (PortRefresh.task n X.line.desk X.cap)≤b.scan) :
    prep + ringFee a.tab n X + 30000*PortBill.physical n + 64 ≤
      cost b (tariff a fuel deg n) := by
  have h₁ : PortScanTariff.price a.tab 1060≤PortAdaptive.factor (total a fuel) deg n :=
    Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_trans
      (Nat.le_max_right _ _) (Nat.le_max_left _ _)) (Nat.le_max_left _ _))
      (Nat.le_trans (Nat.le_max_left _ _) hc))
      (Nat.le_trans (show fuel≤total a fuel by unfold total;omega)
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))))
  have P := Nat.mul_le_mul_right (b.scan*width n) h₁
  have R := Nat.mul_le_mul_left (PortAdaptive.factor (total a fuel) deg n)
    (show b.scan*width n≤cost b (rent n (kernel a n)) by
      simp only [cost,PhaseMachine.Bill.price,rent];omega)
  rw [tariff,PortFuel.scale]
  refine Nat.le_trans ?_ (Nat.le_trans P R)
  let U:=PortScanTariff.unit a.tab
  have factor:StencilShearLoop.factor a.tab+600≤3*U:=by
    unfold U PortScanTariff.unit StencilPivotBuild.price StencilShearLoop.factor;omega
  have z:=Nat.le_trans price (Nat.mul_le_mul_right (b.scan*width n) factor)
  have lim:=Nat.mul_le_mul
    (show 330*PortBill.physical n+7*(FiveScan.reads (PortRefresh.task n X.line.desk X.cap)+1)
      ≤340*b.scan by unfold PortBill.physical at *;omega) (PortScanTariff.bound a.tab hn)
  change _ ≤340*b.scan*(U*width n) at lim
  rw [Nat.mul_mul_mul_comm] at lim
  have c:=Nat.mul_le_mul (show 1900≤U by unfold U PortScanTariff.unit StencilPivotBuild.price;omega)
    (Nat.le_mul_of_pos_right b.scan (FiveBound.width_pos hn))
  unfold ringFee Cutoff.seekFee
  change _≤(1060*U+1)*(b.scan*width n)
  rw [Nat.add_mul (1060*U),Nat.mul_assoc 1060]
  rw [Nat.mul_assoc 340] at lim
  rw [Nat.mul_assoc 3] at z
  have positive : 64≤PortBill.physical n:=by unfold PortBill.physical;omega
  omega

theorem cappedDebit {W:Book F P} {b:BoardCalendar.Sample F P}
    {n:Nat} (p:Extends V W) :
    PortBill.physical n + FiveScan.reads b.shot.task ≤
      (diff (spent n (put W b.shot)) (spent n V)).scan := by
  have jobs : FiveBill.touches V.log.edits ≤ FiveBill.touches W.log.edits :=
    PortPrefix.sum_more _ p.edits
  have out : FiveScanCost.total V.log.outer ≤ FiveScanCost.total W.log.outer :=
    PortPrefix.sum_more _ p.outer
  have inn : FiveScanCost.total V.log.inner ≤ FiveScanCost.total W.log.inner :=
    PortPrefix.sum_more _ p.inner
  have count:=Nat.mul_le_mul_left (PortBill.physical n)
    (Nat.add_le_add p.outer.length_le p.inner.length_le)
  have qr:=p.reads.length_le
  have edits:=p.edits.length_le
  have lim:(spent n V).scan≤(spent n W).scan:=by
    simp only [spent,PortPrefix.tab,PortBill.invoice,PortBill.visits];omega
  have ac:=congrArg PhaseMachine.Bill.scan (PortOuterDebit.debit W b.shot n)
  change (spent n (put W b.shot)).scan-(spent n W).scan=
    PortBill.physical n + FiveScan.reads b.shot.task at ac
  simp only [diff]
  omega

variable (q:Toll g y z e δ)

def Toll.reloaded (q:Toll g y z e δ) := g.prepared q.closed q.scan
def Toll.timer (q:Toll g y z e δ) (l:Log F P) := q.reloaded.clock l
def Toll.post (q:Toll g y z e δ) (l:Log F P) :=
  put (sweptBook u g.X.line V) (q.timer l).shot
def Toll.after (q:Toll g y z e δ) (l:Log F P) (off:y.index 87=0) :
    Live t sc u (q.post l) y :=
  q.hit.resident off l

include q
theorem Toll.frozen (h:Journaled g d label pts l) :
    (q.timer l).s.Reversible q.reloaded.X.line.mark ∧
    (q.timer l).s.Covered ∧ (q.timer l).s.Uniform := by
  have rev:=h.re
  have cov:=h.cov
  have equ:=h.uniform
  unfold BoardCalendar.Log.Reversible at rev
  unfold BoardCalendar.Log.Covered at cov
  unfold BoardCalendar.Log.Uniform at equ
  rw [h.same] at rev cov equ
  have p:=q.scan.path.structural
  change (l.rebind (Sweeper.sweep g.X.line).desk).Reversible (Sweeper.sweep g.X.line).mark ∧
    (l.rebind (Sweeper.sweep g.X.line).desk).Covered ∧
    (l.rebind (Sweeper.sweep g.X.line).desk).Uniform
  unfold BoardCalendar.Log.Reversible BoardCalendar.Log.Covered BoardCalendar.Log.Uniform
  simp only [BoardCalendar.Log.rebind,p.1,p.2.1,p.2.2.2.1]
  exact ⟨rev,cov,equ⟩

theorem Toll.journal (h:Journaled g d label pts l) (legal:u.Legal)
    (off:y.index 87=0) :
    ∃tag,Journaled (q.after l off) d tag (pts++[q.timer l]) ((q.timer l).s.tick δ) ∧
      Debit g.ready d (g.X.pre.shift δ) d (.pulse g.X) ∧
      Account u.n (q.post l) ∧ Extends V (q.post l) ∧ size V<size (q.post l) ∧
      (q.after l off).current.deficit=g.current.deficit := by
  have a:=q.scan.settle (clock:=q.timer l) g.ready h.active q.closed (q.hit.cold off)
    h.cash h.jrn h.tail h.same rfl rfl (fun i m=>g.axes m) legal
  obtain ⟨step,budget,jrn,last,paid,ext,more,_⟩:=a
  obtain ⟨tag,m⟩:=step.next
  obtain ⟨rev,cov,equ⟩:=q.frozen h
  refine ⟨tag,⟨m,budget,jrn,last,rfl,rev,cov,equ⟩,step,paid,ext,more,?_⟩
  change ParityDefect.defect (Sweeper.sweep g.X.line).desk.shelf.B (graph u) =
    ParityDefect.defect g.X.line.desk.shelf.B (graph u)
  rw [q.scan.path.structural.2.2.2.2.1]

theorem Toll.funded (l:Log F P)
    (h:threshold a extra≤fuel) (deg:Nat) (same:t=a.tab) :
    tollFee t u.n g.X + 30000*PortBill.physical u.n + 64 ≤
      cost (diff (spent u.n (q.post l)) (spent u.n V)) (tariff a fuel deg u.n) := by
  subst t
  have full:=q.scan.plan.space.legal
  have pos:=Nat.lt_of_lt_of_le full.1 full.2
  have scan:=(PortCue.grows V (SignedSweep.calls u g.X.line)).1
  have ext:=(PortOuterDebit.more (sweptBook u g.X.line V) (q.timer l).shot).1
  have more:V.log.outer.length<(q.post l).log.outer.length:=by
    change _ < (V.log.outer++[(q.timer l).shot.task]).length
    simp
  have price:=q.scan.funded g.ready.state.mounted.st ext more
  exact chargeCapped (X:=g.X.pre) pos h deg price
    (cappedDebit (W:=sweptBook u g.X.line V) (b:=q.timer l) scan)

#print axioms chargeCapped
#print axioms cappedDebit
#print axioms Toll.frozen
#print axioms Toll.journal
#print axioms Toll.funded
end PortEpoch.Later
