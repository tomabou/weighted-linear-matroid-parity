import StencilPivotBuild
import PortOuterDebit
import PortDeadlineBudget

/-!
The lazy scan uses the same tariff and transcript as the eager reference.
A packet contains one real point dispatch including return, one complete
deadline heap repair, and 64 further instructions. A fixed multiple of
N plus the number of misses and the optional winner covers setup and
refresh. The index-path allowance remains separately available.
No independent per-query transcript entry is charged for these probes.
-/
namespace PortScanTariff
open Lean.Grind PortPrefix PortBill PortFuel PortDispatchLedger
open ParityPrice (Lex)
open FiveScan (Task)
open FiveStore (Store)
open FiveBound (width)
open PortDispatchSteps (Transition)
open PortStencilNext (addr)
open PortController (step)
open PhaseMachine (Bill)
open RollKernel (Recipe)
open RollCode (Tape pack)
open TensorBlocks (Table)
open StencilRelink (Buffer Frame)
open ParityCode ParityRectRun

variable {k n c q W d K R : Nat}

/-- Includes the literal return from the seven-way dispatcher. -/
def readFee (t : Table) (n : Nat) := StencilRawRead.cost t (width n)+19

def packet (t : Table) (n : Nat) :=
  readFee t n+(28*PortDeadlineBudget.height (physical n)+4)+64

def unit (t : Table) := StencilPivotBuild.price t+700
def price (t : Table) (K : Nat) := K*unit t+1

theorem bound (t : Table) (hn : 0<n) :
    packet t n ≤ unit t*width n := by
  have w := FiveBound.width_pos hn
  have read := StencilPivotBuild.chargedRead t w
  have lim := PortDeadlineBudget.height_le (N:=physical n) (Nat.mul_pos (by decide : 0<64) hn)
  have small := PortBill.levels hn
  rw [packet,readFee,unit,Nat.add_mul]
  omega

theorem packetFits (t : Table) (hW : W≤physical n)
    (hd : d≤PortDeadlineBudget.height W) : readFee t n+(28*d+4)+64≤packet t n := by
  have e := FiveIndexCost.monotone (Nat.mul_le_mul hW hW)
  unfold packet PortDeadlineBudget.height at *
  omega

theorem pay (t : Table) (hn : 0<n) (hc : price t K≤c) (deg R : Nat)
    (b : Bill) (cap : q≤K*b.scan) :
    q*packet t n+b.index≤cost b (prices n c deg R) := by
  have high : price t K≤PortAdaptive.factor c deg n :=
    Nat.le_trans hc (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  have w := Nat.mul_le_mul cap (bound t hn)
  rw [Nat.mul_mul_mul_comm] at w
  have extra : b.scan*width n≤cost b (rent n R) ∧ b.index≤cost b (rent n R) := by
    simp only [cost,Bill.price,rent];omega
  rw [PortFuel.scale]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ high)
  rw [price,Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (Nat.le_trans w (Nat.mul_le_mul_left _ extra.1)) extra.2

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {s : Store F} {x : Tape F} {D ret : Nat} {front back : Program}
  {sc : Scalars P} {u : Input F P}

theorem dispatch (a : Recipe .rect (2*k) (4*k+1)) (ret : Nat) (sc : Scalars P)
    (u : Input F P) (ctrl : Ctrl F P) (front back : Program)
    (b : Buffer a.tab s (physical u.n) (width u.n) D x) (tag : x.ix 17=0)
    (hi : x.ix 20<physical u.n) (hj : x.ix 21<physical u.n) :
    ∃ y l, Segment (step (body a ret front back) sc u)
      (pack ctrl x (addr front)) (pack ctrl y ret) l ∧
      l≤readFee a.tab u.n ∧ y.mem 1=FiveStore.eval s (x.ix 20) (x.ix 21) ∧
      Buffer a.tab s (physical u.n) (width u.n) D y ∧ Frame a.tab (physical u.n) D x y := by
  obtain ⟨y,r,b',f,value⟩ := PortDispatch.read a u.n b tag hi hj
  obtain ⟨j,e,cost⟩ := PortStencilPortal.call ret sc u ctrl (PortController.program []++front) back r
  exact ⟨y,j,by simpa only [body,step,PortStencilPortal.wrap_eq,List.length_append,addr] using e,
    by unfold readFee;omega,value,b',f⟩

variable [Std.IsLinearOrder P] [OrderedAdd P]
  {a : Recipe .rect (2*k) (4*k+1)} {v : Book F P} {deg : Nat} {start y : Ctrl F P}
  {post : Ctrl F P→Prop} {l : Nat}

def pops (z : Task Nat Nat (Lex P) F) :=
  (FiveScanFast.run z).1.misses.length+(FiveScanFast.run z).1.winner.toList.length

theorem actual (z : Task Nat Nat (Lex P) F) : pops z=FiveScan.reads z := by
  rw [pops,(FiveScanFast.agree z).1,FiveScan.reads]

def inner (v : Book F P) (z : Task Nat Nat (Lex P) F) : Book F P :=
  {v with log := {v.log with inner := v.log.inner++[z]}}

theorem debit (v : Book F P) (z : Task Nat Nat (Lex P) F) (n : Nat) :
    diff (spent n (inner v z)) (spent n v) =
      (⟨physical n+FiveScan.reads z,0,0,FiveIndexCost.allowance z⟩ : Bill) := by
  simp only [diff,spent,tab,invoice,visits,inner,FiveScanCost.total,FiveIndexCost.paths,
    List.length_append,List.length_cons,List.length_nil,List.map_append,List.map_cons,
    List.map_nil,List.sum_append_nat,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.sub_self,
    Nat.mul_add,Nat.mul_one]
  congr 1 <;> omega

theorem outerStep (z : FiveScanOuter.Snapshot Nat Nat (Lex P) F)
    (hn : 0<u.n) (hc : price a.tab K≤c)
    (cap : q≤K*(physical u.n+pops z.task))
    (e : Segment (step (body a ret front back) sc u) start y l)
    (lim : l≤q*packet a.tab u.n+FiveIndexCost.allowance z.task) (ok : post y) :
    Transition a ret front back sc u c deg v (PortOuterDebit.put v z)
      (diff (spent u.n (PortOuterDebit.put v z)) (spent u.n v)) start post := by
  refine .host rfl rfl e ?_ ok
  rw [PortOuterDebit.debit]
  rw [actual] at cap
  exact Nat.le_trans lim (pay a.tab (q:=q) hn hc deg (kernel a u.n)
    ⟨physical u.n+FiveScan.reads z.task,0,0,FiveIndexCost.allowance z.task⟩ cap)

theorem innerStep (z : Task Nat Nat (Lex P) F) (hn : 0<u.n) (hc : price a.tab K≤c)
    (cap : q≤K*(physical u.n+pops z))
    (e : Segment (step (body a ret front back) sc u) start y l)
    (lim : l≤q*packet a.tab u.n+FiveIndexCost.allowance z) (ok : post y) :
    Transition a ret front back sc u c deg v (inner v z)
      (diff (spent u.n (inner v z)) (spent u.n v)) start post := by
  refine .host rfl rfl e ?_ ok
  rw [debit]
  rw [actual] at cap
  exact Nat.le_trans lim (pay a.tab (q:=q) hn hc deg (kernel a u.n)
    ⟨physical u.n+FiveScan.reads z,0,0,FiveIndexCost.allowance z⟩ cap)

#print axioms dispatch
#print axioms pay
#print axioms actual
#print axioms outerStep
#print axioms innerStep
end PortScanTariff
