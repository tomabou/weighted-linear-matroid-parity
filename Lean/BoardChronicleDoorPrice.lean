import BoardChronicleTicketBatch
import BoardChronicleRecutTariff


namespace PortEpoch.Physical.Door
open Lean.Grind ParityCode ParityPrice
open FiveStore (Store)
open PortChart.Exit (Books)
open PortChart.Exit.Chronicle (dust AllSeats FullSeat AllChildren)
open PortChart.Exit.Reopen.Gauge.Heritage (Child)
open PortController (grand)
open PortLedger (Record)
open PortBill (physical)
open PortPrefix (Book Extends size spent diff)
open PortPivotBook (held)
open TensorBlocks (Table)
open FiveBound (width)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {F P:Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u:Input F P} {w:Books P} {d e:Record} {M k N n i j a b c:Nat} {s:Store F}
  {V W:Book F P} {xs ys zs:List Ticket}


open PortChart.Exit (Station Cabinet)
open PortRoster (Roster)
open ForestLine.Executable (Frontline)
open Schur (parent gate)
open PortChart.Exit.Doorway (Counted)
open BoardWalk (Tiles)
variable {q:Tiles} {x y:Ctrl F P} {R S D p:Nat} {rows owners keys:List Nat}
  {t:Table} {X:Frontline F P} {rr:Roster} {sc:Scalars P}


open RollKernel (Recipe)
open PortBill (cost rent)
open PhaseMachine (Bill)
open PortDispatchLedger (kernel)
variable {A:Nat} {T:Book F P} {B:Bill}

/-- Unit price for the actual rank, two donor retirements, roster
deletions, single post-Schur read and low-register spill/restore. -/
def pulseRate (a:Recipe .rect (2*A) (4*A+1)) :=
  2300 + 2*StencilPivotBuild.factor a.tab + 3*StencilEdit.factor a.tab

theorem pulseBound (a:Recipe .rect (2*A) (4*A+1)) (pos:0<n)
    (scan:physical n≤B.scan) (reb:j≤B.rebuilds) :
    pulseFee a n j ≤ pulseRate a * cost B (rent n (kernel a n)) := by
  let L:=(physical n)^2 + kernel a n
  let M:=physical n*width n
  have lower:64≤physical n:=by unfold physical;omega
  have fee:=StencilPivotBuild.charged a.tab (show 0<physical n by omega) (FiveBound.width_pos pos)
  have work:physical n≤M:=Nat.le_mul_of_pos_right _ (FiveBound.width_pos pos)
  have resets:j*(kernel a n + 256*(physical n)^2)≤256*(j*L):=by
    rw [Nat.mul_left_comm 256]
    exact Nat.mul_le_mul_left _ (by unfold L;omega)
  have need:M+j*L≤cost B (rent n (kernel a n)):=by
    have r:=Nat.mul_le_mul_right (width n) scan
    have q₁:=Nat.mul_le_mul_right L reb
    change M≤_ at r
    change _ ≤ B.scan*width n+B.factors*M+B.rebuilds*L+B.index*1
    omega
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left (pulseRate a) need)
  unfold pulseRate
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2,Nat.mul_assoc 3]
  simp only [Nat.mul_add]
  unfold pulseFee driveFee controlFee dockFee perSide portage Schur.charge
    Schur.route Schur.clearFee Schur.inspectFee
  rw [Nat.mul_assoc 3 (StencilEdit.factor a.tab)]
  unfold kernel at resets
  unfold M at *
  omega

/-- Charges (1) the exact tapes of bookkeeping index tests,
(2) only actual field reads, and (3) an arbitrary fixed number of
additional linear stripe passes; the last factor does not vary with u. -/
def stripeRate (t:Table) (h:Nat) := 64*h+StencilPivotBuild.price t

def stripeCost (t:Table) (n h keys reads owners:Nat) :=
  h*(physical n+keys*physical n+owners*physical n)+reads*PeelProbe.fee t (width n)

theorem stripeBound (t:Table) (h:Nat) (legal:u.Legal)
    (scan:physical u.n+(rail u keys xs rr X w k owners).length≤B.scan) (S:Nat) :
    stripeCost t u.n h keys.length xs.length owners.length ≤
    stripeRate t h * cost B (rent u.n S) := by
  have hn:=Nat.lt_of_lt_of_le legal.1 legal.2.1
  have p:physical u.n≤64*(2*grand u):=by
    rw [PortEpoch.dimension]
    have hm:=legal.1
    unfold physical PortBill.lines;omega
  have f:=Nat.mul_le_mul_left keys.length p
  rw [Nat.mul_left_comm keys.length] at f
  rw [railCount] at scan
  have tally:physical u.n+keys.length*physical u.n+owners.length*physical u.n ≤ 64*B.scan:=by omega
  have more:B.scan≤B.scan*width u.n:=Nat.le_mul_of_pos_right _ (FiveBound.width_pos hn)
  have deals:=Nat.mul_le_mul_left h (Nat.le_trans tally (Nat.mul_le_mul_left _ more))
  rw [Nat.mul_left_comm h 64,←Nat.mul_assoc] at deals
  have probe:PeelProbe.fee t (width u.n) ≤ StencilPivotBuild.price t*width u.n:=by
    have :=StencilPivotBuild.chargedRead t (FiveBound.width_pos hn)
    unfold PeelProbe.fee;omega
  have reads:=Nat.mul_le_mul (show xs.length≤B.scan by omega) probe
  rw [Nat.mul_left_comm B.scan] at reads
  have small:B.scan*width u.n≤cost B (rent u.n S):=by
    simp only [cost,PhaseMachine.Bill.price,rent];omega
  refine Nat.le_trans ?_ (Nat.mul_le_mul_left (stripeRate t h) small)
  rw [stripeRate,Nat.add_mul]
  exact Nat.add_le_add deals reads

#print axioms pulseBound
#print axioms stripeBound
end PortEpoch.Physical.Door

