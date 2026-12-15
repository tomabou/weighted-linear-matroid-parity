import WordGaugeLayoutInvoice
import WordFieldReturnTotal
import WordGrowRoute
import WordSpotFiscal
namespace WordRAM.FieldCPU.ContactSeed.Invoice
open Lean.Grind ParityCode RollKernel
open PortBill (physical)
open FiveBound (width)
open StencilPort (header)
open TensorBlocks (Table)
open PortGauge
open ContactPeel (bitmapCost installedNumericFee boundConstant)
open PortChart.Exit.RoundState.Rotor (Cursor)
open Native (Enabled)
open WordRelative.Source
open WordRAM.Native.Low32.Chrono.Tint.Alumni
open PortController (grand)
open WordRAM.Native.Low32.Chrono.Tint.Archive (count)
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.Native.Consult.Track.Flow.Fuse.Stage (divisor multiplier divisorPower)
open PortChart.Exit.Reopen.Gauge.Device (required)
open _root_.WordRAM.Native.Bias.Account
open WordAudit.Clock.Agenda.Send (hardMax)
open Gift.Restore (highWidth highRows)
open WordAudit.Foreign.Weave (cacheCost)
set_option maxRecDepth 9200
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {T:TensorBlocks.Table} {c:Cursor sc u}
  {n l j d N L R:Nat} {a:Recipe .rect (2*l) (4*l+1)}

theorem rectangular (a:Recipe .rect (2*l) (4*l+1)) (hn:0<n):
    StencilRepeat.fee a (physical n)≤divisor a n*(n*n):=by
  rw [Nat.mul_comm (divisor a n),←Nat.pow_two n]
  exact FiveBoundKernels.fit (Nat.pow_pos hn)

theorem overhead (legal:u.Legal):
    Gift.Restore.allowance u (hardMax u)+350000*(grand u*grand u*highWidth u)+
      22400*(u.n*u.n)+22+8484*u.n+154≤6000000*unitCost u.n:=by
  obtain ⟨u₁,u₂,u₃⟩:=Returning.bridge legal
  have h:=Nat.lt_of_lt_of_le legal.1 legal.2.1
  have n:=Nat.le_mul_of_pos_right u.n h
  have sq:=(one h).2.1
  have g:grand u≤2*u.n:=by have a:=legal.2.1;unfold grand ParityPriceDigits.count Input.n at *;omega
  unfold Gift.Restore.allowance hardMax cacheCost unitCost highWidth
  unfold Rise.phaseUnit at u₁
  rw [Nat.mul_assoc (grand u)]
  unfold unitCost at sq
  omega

def levy (a:Recipe .rect (2*l) (4*l+1)) (d:Nat):=
  totalRate a.tab d 1 (required a) 0 1+2526023000+carryRate a.tab

def budget (a:Recipe .rect (2*l) (4*l+1)) (d n:Nat):=
  levy a d*(unitCost n*divisor a n)

theorem linearize (a:Recipe .rect (2*l) (4*l+1)) (d:Nat) (p:1≤R):
    totalRate a.tab d R (required a) 0 n≤totalRate a.tab d 1 (required a) 0 1*R:=by
  have eq (s m:Nat):totalRate a.tab d s (required a) 0 m=
      totalRate a.tab d 0 (required a) 0 1+(128+65*PortPivotFee.base a.tab+128+129*required a)*s:=by
    unfold totalRate staticCost account installedRate rollRate extras boundConstant PortAdaptive.factor
    simp only [Nat.pow_zero, Nat.mul_one]
    ring
  rw [eq R n,eq 1 1,Nat.mul_one,Nat.add_mul (totalRate _ _ _ _ _ _)]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ p) _

theorem inflate (a:Recipe .rect (2*l) (4*l+1)) (d n:Nat):
    (totalRate a.tab d (divisor a n) (required a) 0 n+2520023000+carryRate a.tab+6000000)*
       unitCost n ≤ budget a d n:=by
  have p:1≤divisor a n:=Nat.succ_pos _
  have h:=linearize (n:=n) a d p
  have c:=Nat.le_mul_of_pos_right (carryRate a.tab) p
  rw [budget,Nat.mul_comm (unitCost n),←Nat.mul_assoc]
  apply Nat.mul_le_mul_right
  unfold levy
  rw [Nat.add_mul,Nat.add_mul]
  omega

def scale (a:Recipe .rect (2*l) (4*l+1)) (d:Nat):=levy a d*2*multiplier a
theorem cap_power (a:Recipe .rect (2*l) (4*l+1)) (d:Nat) (hn:0<n):
    budget a d n^(2*l)≤scale a d^(2*l)*n^(5*l+1):=by
  have b:=FiveBound.base_power hn l
  have h:=Nat.mul_le_mul_left ((levy a d)^(2*l)) (Nat.mul_le_mul b (divisorPower a hn))
  rw [budget,unitCost,←Nat.pow_two n,Nat.mul_pow,Nat.mul_pow (n^2*width n)]
  apply Nat.le_trans h
  rw [Nat.pow_succ n (5*l)]
  simp only [scale,Nat.mul_pow]
  exact Nat.le_of_eq (by ring)

def finishWork (u:Input F P):=
  Gift.Restore.allowance u (hardMax u)+22400*(u.n*u.n)+22

def busyWork (T:TensorBlocks.Table) (c:Cursor sc u):=
  Gift.Restore.allowance u (hardMax u)+350000*(grand u*grand u*highWidth u)+Signals.cap c+
        Flag.charge T c+(rebaseFee T u.n+11)

/-- After the first 46 instructions and the probe, no more classifier toll.
The stopped scan and the grammar of the live transition have a common bound. -/
theorem stop (a:Recipe .rect (2*l) (4*l+1)) (legal:u.Legal) (d:Nat):
    finishWork u≤budget a d u.n:=by
  have h:=overhead legal
  have g:=inflate a d u.n
  rw [Nat.add_mul] at g
  unfold finishWork
  omega

theorem restart {j₀ k h i r t:Nat}
    (en:Enabled a.tab sc u (contactAt c).x) (busy:0<(after c).debt u)
    (d:Nat)
    (newFee:j₀*width u.n≤freshLimit c)
    (rackFee:k*width u.n≤2*((src c).board.old.length+2*(src c).board.new.length))
    (start:i≤h+busyWork a.tab c)
    (layout:j≤2*Flag.Layout.allowance a.tab u.n)
    (deck:r≤20+99*physical u.n+count c*CardWords.fee (physical u.n))
    (paid:t≤1+176+(repairBase a c j₀+4+Flag.Fresh.fullFee a.tab true c+(20+13*grand u+
        installedNumericFee a c (divisor a u.n) k+contactFee a.tab c d (required a) 0 (divisor a u.n)))+
        348+Rise.returnCost c (highRows u) (highWidth u) (Rise.priceAt u)+
        (43+(physical u.n-(after c).book.cs.length)*87)):
    i+(j+r+t+1)≤h+budget a d u.n:=by
  have hn:=Nat.lt_of_lt_of_le en.legal.1 en.legal.2.1
  have fee:=Returning.combined en busy d (required a) 0 newFee rackFee (rectangular a hn)
  have cards:=carry_bound en.legal (en.reenter busy).reached
  have g:=inflate a d u.n
  have h₁:=overhead en.legal
  rw [Nat.add_mul,Nat.add_mul] at g
  unfold carry at cards
  unfold busyWork at start
  unfold unitCost at cards g h₁
  simp only [highRows, highWidth] at paid start h₁
  omega

#print axioms restart
#print axioms stop

#print axioms inflate
#print axioms cap_power
end WordRAM.FieldCPU.ContactSeed.Invoice
