import BoardChronicleRecutStamp
import PortArmPay
namespace PortEpoch.Physical.Recut
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortChart.Exit (latch)
open PortChart.Exit.Chronicle (Patch)
open PortBill (physical)
open FiveBound (width)
open TensorBlocks (Table)
open FiveStore (Store eval Op)
open PortPrefix (Book Extends)
open PortClip (append)
open PortPulseRetire (ops retired)
open PortChart.Exit.Sweeper.Evict (Trace)
open PortPivotBook (held)
open Door (Stamp)
open PortRoster (Roster)
open ForestLine.Executable (Desk Frontline Cutout)
open ParityUnits (Units)
open FiveStoreLayout (record empty)
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {t : Table} {u : Input F P} {x y z : Ctrl F P}
  {n R r k i j p q : Nat} {s s₁ s₂ : Store F}
  {a d : Desk F P} {ms ds:Nat→Option Nat} {c:Cutout} {xs:List Nat}
  {X:Frontline F P} {b:Units X.desk.s.g Nat} {rr:Roster} {V : Book F P}


open RollKernel (Recipe)
open PortBill (rent cost)
open PortPrefix (spent diff)
open PhaseMachine (Bill)
open FiveStoreBudget (adds credit)
open PortChart.Exit.Sweeper.Evict (calls)
open PortArmPay (minimum)
variable {A:Nat} {W T:Book F P} {B:Bill} {m:Nat}

def extra (N m:Nat) := (145*N+32)*m + 1000*N+260

def surcharge (a : Recipe .rect (2*A) (4*A+1)) := minimum a+1300

theorem indexed (n m:Nat) (hn:0<n) :
    extra (physical n) m ≤ 1300*(physical n * width n+2*m*(physical n*width n)) := by
  have lower:64≤physical n:=by unfold physical;omega
  have space:=Nat.le_mul_of_pos_right (physical n) (FiveBound.width_pos hn)
  have pay:=Nat.mul_le_mul_right m (show 145*physical n+32≤150*(physical n*width n) by omega)
  rw [Nat.mul_assoc 150,Nat.mul_comm (physical n*width n)] at pay
  unfold extra
  rw [Nat.mul_assoc 2 m]
  omega

theorem allocation (a:Recipe .rect (2*A) (4*A+1)) (hn:0<n)
    (scan:physical n≤B.scan) (rank:2*m≤B.factors) (reset:r+q≤B.rebuilds) :
    budget a n m r q + extra (physical n) m ≤
    surcharge a * cost B (rent n (StencilRepeat.fee a (physical n))) := by
  let N:=physical n
  let W:=N*width n
  let L:=N^2+StencilRepeat.fee a N
  have fixed := PortArmPay.fixed a hn (Nat.le_refl _) r
  have varied := PortArmPay.variablePay a (Nat.le_refl _) n m q
  have ram:=indexed n m hn
  have low : W+2*m*W+(r+q)*L ≤ cost B (rent n (StencilRepeat.fee a N)):=by
    have u:=Nat.mul_le_mul_right (width n) scan
    have v:=Nat.mul_le_mul_right W rank
    have z:=Nat.mul_le_mul_right L reset
    change _≤B.scan * width n+B.factors*W+B.rebuilds*L+B.index*1
    change W≤_ at u
    omega
  have whole:=Nat.mul_le_mul_left (surcharge a) low
  refine Nat.le_trans ?_ whole
  unfold budget PortArm.Donor.fee
  change _≤minimum a*(W+r*L) at fixed
  change _≤minimum a*(2*m*W+q*L) at varied
  change _≤1300*(W+2*m*W) at ram
  rw [surcharge,Nat.add_mul,Nat.add_mul r,Nat.mul_add (minimum a),
    Nat.mul_add (minimum a),Nat.mul_add (minimum a),Nat.mul_add 1300]
  rw [Nat.mul_add (minimum a)] at fixed varied
  omega

theorem used.recorded (p:used n a d c k s s₁ r) (V:Book F P) (ds:Nat→Option Nat) (q:Nat) :
    let W:=note V n s a d ds c k r q
    W.resets=V.resets+(r+q) ∧
    (V.log.edits.map FiveStoreBudget.credit).sum + 2*(observed d ds c (physical n)).length ≤
      adds W.log.edits := by
  have c₀:=PortPulseRetire.credits F (observed d ds c (physical n))
  dsimp only
  unfold note retired stage
  rcases p with ⟨eq,_,rfl⟩|⟨_,eq,_⟩
  · rw [eq]
    refine ⟨by rw [Nat.zero_add],?_⟩
    change adds V.log.edits + 2*(observed d ds c (physical n)).length ≤
      adds (V.log.edits++ops F (observed d ds c (physical n)))
    rw [←c₀]
    simp only [adds,List.map_append,List.sum_append_nat]
    exact Nat.le_refl _
  rw [eq]
  simp only [adds] at c₀
  simp only [append,adds,List.map_append,List.sum_append_nat,c₀]
  omega

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
theorem used.funded (p:used n a d c k s s₁ r) (b:Recipe .rect (2*A) (4*A+1))
    (hn:0<n) (prior:Extends W V) (before:W.resets≤V.resets)
    (after:Extends (note V n s a d ds c k r q) T)
    (up:(note V n s a d ds c k r q).resets≤T.resets)
    (ext:Extends W T) (more:W.log.outer.length<T.log.outer.length) :
    let m:=(observed d ds c (physical n)).length
    budget b n m r q+extra (physical n) m≤
      surcharge b * cost (diff (spent n T) (spent n W)) (rent n (StencilRepeat.fee b (physical n))) := by
  obtain ⟨rew,chg⟩:=p.recorded V ds q
  apply allocation b hn
  · simpa only [Nat.add_zero] using Door.enrich (n:=n) (i:=0) ext
      (by simpa only [Nat.add_zero] using ext.reads.length_le) more
  · have front:=PortPrefix.sum_more FiveStoreBudget.credit prior.edits
    have back:=PortPrefix.sum_more FiveStoreBudget.credit after.edits
    change _ ≤ adds T.log.edits-adds W.log.edits
    simp only [adds] at chg ⊢
    omega
  · change r+q≤T.resets-W.resets
    omega

#print axioms indexed
#print axioms allocation
#print axioms used.recorded
#print axioms used.funded
end PortEpoch.Physical.Recut

