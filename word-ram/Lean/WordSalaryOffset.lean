import WordSalaryOpening
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {dir send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)




namespace Opening
open SinglePortStart PortPivot
open PortChart (Job)
open Seed (Metadata stamp bid delta edge up down result)
open Seed.Gate.Serial (Retained)
open WordRelative.Source (initialSheet)
variable {J : Job F P} {v₀ : Ctrl F P} {prog : PortChart.Cmd}

open Write (Stable Header Exact)
variable {pay : Nat} {xs : Nat→Nat→Int} {e : Expr}
structure Offset (ρ : Env b) (n m o : Nat) : Prop extends Header ρ n m where
  base : atReg ρ .ti o
  room : Small b (o+m)

def cell (e : Expr) : Cmd := .store .gram .zero (.add (.reg .ti) (.reg .old)) (.reg .dig) e
def fill (e : Expr) : Cmd := .loop .dig (.reg .inner) (cell e)
def draw (e : Expr) : Cmd := .loop .old (.reg .ti) (fill e)

structure Wrote (old h : Mem b) (n o i k : Nat) (xs : Nat→Nat→Int) : Prop extends Stable old h where
  before : ∀j,Small b j→j<o→∀l,get h .gram 0 j l=get old .gram 0 j l
  past : ∀ j<i, ∀ l<n+1, get h .gram 0 (o+j) l=xs j l
  cur : ∀ l<k, get h .gram 0 (o+i) l=xs i l

theorem Wrote.step (p : Wrote old h n o i k xs) (a : Offset ρ n m o) (d : Exact e old n m xs pay)
    (si : i≤m) (sk : k≤n) :
    ∃ h' q, Exec h (bind (bind ρ .old i) .dig k) (cell e) h' q ∧
      Wrote old h' n o i (k+1) xs ∧ q≤pay+6 := by
  have vi := a.count.small.down (show i≤m+1 by omega)
  have vk := a.width.small.down (show k≤n+1 by omega)
  let ρ' := bind (bind ρ .old i) .dig k
  have ai : atReg ρ' .old i := one_saved (one_bound vi) (by decide)
  have ak : atReg ρ' .dig k := one_bound vk
  have c : Const ρ' := ⟨one_saved (one_saved a.one (by decide)) (by decide),
      one_saved (one_saved a.neg (by decide)) (by decide),a.space⟩
  obtain ⟨_,val,le⟩ := d.value p.toStable c ai ak si sk
  have fit := c.fits (z:=xs i k) (by have := d.size _ si k (by omega);omega)
  have ao : atReg ρ' .ti o:=one_saved (one_saved a.base (by decide)) (by decide)
  have sa : Small b (o+i):=a.room.down (by omega)
  have sum : Eval h ρ' (.add (.reg .ti) (.reg .old)) ((o+i:Nat):Int) 3:=by
    rw [Int.natCast_add]
    exact .add (var_read ao) (var_read ai) (by unfold Fits;unfold Small at sa;omega)
  refine ⟨_,_,.store zero_read sum (var_read ak) val,
    ⟨p.toStable.store _ _ _,?_,?_,?_⟩,by omega⟩
  · intro j sj hj l
    rw [←p.before _ sj hj]
    simp [get,put,idx_eq sj,show j≠o+i by omega]
  · intro j hj l hl
    rw [read_put _ _ _ small_zero (sa.down (show o+j≤o+i by omega)) (a.width.small.down (Nat.le_of_lt hl)) _ _ _ fit]
    rw [ite_eq_right (by omega)];exact p.past _ hj _ hl
  intro l hl
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with lt|rfl
  · rw [read_put _ _ _ small_zero sa (vk.down (Nat.le_of_lt lt)) _ _ _ fit]
    rw [ite_eq_right (by omega)];exact p.cur _ lt
  exact written small_zero sa vk fit

theorem Wrote.row (p : Wrote old h n o i 0 xs) (a : Offset ρ n m o) (d : Exact e old n m xs pay)
    (si : i≤m) (k : Nat) (sk : k≤n+1) :
    ∃ h' q, Steps h (bind ρ .old i) .dig (cell e) k h' q ∧
      Wrote old h' n o i k xs ∧ q≤1+(pay+9)*k := by
  induction k with
  | zero => exact ⟨_,_,.start,p,by omega⟩
  | succ k ih =>
    obtain ⟨_,_,r,cur,le⟩ := ih (by omega)
    obtain ⟨_,_,more,done,limit⟩ := cur.step a d si (by omega)
    exact ⟨_,_,.step r (a.width.small.down (by omega)) more,done,by rw [Nat.mul_succ];omega⟩

theorem steps (a : Offset ρ n m o) (d : Exact e old n m xs pay) (i : Nat) (si : i≤m+1) :
    ∃ h q, Steps old ρ .old (fill e) i h q ∧ Wrote old h n o i 0 xs ∧
      q≤1+(7+(pay+9)*(n+1))*i := by
  induction i with
  | zero => exact ⟨_,_,.start,⟨Stable.refl,fun _ _ _ _=>rfl,by simp,by simp⟩,by omega⟩
  | succ i ih =>
    obtain ⟨_,_,r,cur,le⟩ := ih (by omega)
    obtain ⟨_,_,more,done,limit⟩ := cur.row a d (by omega) _ (Nat.le_refl _)
    refine ⟨_,_,.step r (a.count.small.down (by omega))
      (.loop (var_read (one_saved a.width (by decide))) more),
      ⟨done.toStable,done.before,?_,by simp⟩,by rw [Nat.mul_succ];omega⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt|rfl
    · exact done.past _ lt
    exact done.cur

theorem execute (a : Offset ρ n m o) (d : Exact e old n m xs pay) :
    ∃ h q, Exec old ρ (draw e) h q ∧ Stable old h ∧
      (∀j,Small b j→j<o→∀l,get h .gram 0 j l=get old .gram 0 j l) ∧
      (∀i≤m, WordAt h n (o+i) (xs i)) ∧ q≤4+(7+(pay+9)*(n+1))*(m+1) := by
  obtain ⟨_,_,r,write,le⟩ := steps a d _ (Nat.le_refl _)
  exact ⟨_,_,.loop (var_read a.count) r,write.toStable,write.before,
    fun _ hi => ⟨a.room.down (by omega),write.past _ (Nat.lt_succ_of_le hi),d.size _ hi⟩,
    by omega⟩

#print axioms execute

end Opening
end Salary
end WordRAM.Native.Low32

