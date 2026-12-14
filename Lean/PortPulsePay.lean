import PortPulseRetire
import PortArmEvict

/-! Payment of the entire two-axis eviction loop, including every
automatic relink. The setup allowance is charged here only if at least
one pair was in fact retired. -/
namespace PortPulseRetire
open Lean.Grind ParityMachine ParityCode
open PortBill (physical lines cost)
open PortLedger (Record Valid created)
open PortFreshPairs (demand)
open PortPrefix (Book Extends Certified size diff spent)
open PortClip (Linked Renew append)
open PortPivotBook (held)
open PortRankLedger (Added Billed)
open FiveStore (Store Op)
open FiveStoreBudget (credit adds tick)
open PortChart.Exit.Sweeper.Evict (Trace)
open PortTrace (Schedule)
open FiveBound (width)
open PhaseMachine (Bill)

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
variable {F P : Type} {u : Input F P} {i d n m k j j₁ j₂ c : Nat}
    {z₀ z₁ : Record} {s s₁ s₂ z : Store F} {v : Book F P} {o : Op F}
    {ds : List Nat} {bill : Bill}

open RollKernel (Recipe)
open PortChart.Exit.Sweeper.Evict (calls)

theorem credits (F : Type) (ds : List Nat) : adds (ops F ds)=2*ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change adds (.retireRow d::.retireCol d::ops F ds)=_
    change 1+(1+adds (ops F ds))=_
    rw [ih,List.length_cons];omega

theorem costPart (h : bill.factors=2*m ∧ bill.rebuilds=j) (n R c deg : Nat) :
    c*((2*m)*(physical n*width n)+j*((physical n)^2+R)) ≤
      cost bill (PortFuel.prices n c deg R) := by
  have margin : c ≤ PortAdaptive.factor c deg n :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  rw [PortFuel.scale,←h.1,←h.2]
  apply Nat.mul_le_mul margin
  simp only [cost,Bill.price,PortBill.rent]
  omega

def minimum (a : Recipe .rect (2*k) (4*k+1)) := StencilEdit.factor a.tab+500

private theorem factor (U m N w : Nat) (hc : U+500≤c) :
    m*((2*U+50)*(N*w))+950*(m*(N*w))≤c*(2*m*(N*w)) := by
  have le := Nat.mul_le_mul_right (m*(N*w)) (Nat.mul_le_mul_left 2 hc)
  rw [Nat.mul_add,Nat.add_mul] at le
  rw [Nat.mul_left_comm m,Nat.add_mul,Nat.mul_assoc 2 m (N*w),←Nat.mul_assoc c 2,
      Nat.mul_comm c 2]
  omega

theorem funded (a : Recipe .rect (2*k) (4*k+1)) (_hn : 0<n) (hc : minimum a≤c) (deg : Nat)
    (h : bill.factors=2*m ∧ bill.rebuilds=j) :
    calls a (physical n) (width n) m j+950*(m*(physical n*width n)) ≤
      cost bill (PortFuel.prices n c deg (StencilRepeat.fee a (physical n))) := by
  apply Nat.le_trans _ (costPart h n _ c deg)
  have first := factor _ m (physical n) (width n) hc
  have h1 : 1≤c := by unfold minimum at hc;omega
  have h2 : 256≤c := by unfold minimum at hc;omega
  have b := Nat.mul_le_mul_right (j*StencilRepeat.fee a (physical n)) h1
  have d := Nat.mul_le_mul_right (j*(physical n)^2) h2
  rw [Nat.one_mul] at b
  rw [calls,Nat.mul_add j,Nat.mul_left_comm j 256,Nat.mul_add j,
    Nat.mul_add c,Nat.mul_add c]
  omega

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [Std.IsLinearOrder P] [OrderedAdd P]

theorem due (h : Billed n v (retired v ds j) bill) :
    bill.factors=2*ds.length ∧ bill.rebuilds=j := by
  rcases h with e|e <;> rw [e] <;>
    change adds (v.log.edits++ops F ds)-adds v.log.edits=2*ds.length ∧ v.resets+j-v.resets=j <;>
    simpa [adds] using (credits F ds)

theorem pay (a : Recipe .rect (2*k) (4*k+1)) (hn : 0<n) (hc : minimum a≤c) (deg : Nat)
    (h : Billed n v (retired v ds j) bill) (ne : ds≠[]) :
    850*physical n+25+calls a (physical n) (width n) ds.length j ≤
      cost bill (PortFuel.prices n c deg (StencilRepeat.fee a (physical n))) := by
  have nat := Nat.le_mul_of_pos_right (physical n) (FiveBound.width_pos hn)
  have live := Nat.le_mul_of_pos_left (physical n * width n) (List.length_pos_iff.mpr ne)
  have low : 0<physical n := by unfold physical;omega
  have out := funded a hn hc deg (due h)
  omega

#print axioms funded
#print axioms pay
end PortPulseRetire
