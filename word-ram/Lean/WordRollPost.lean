import WordRollRows
import WordSalaryRenew
namespace WordRoll
open Lean.Grind ParityCode ParityPrice ParityBud ForestLine.Executable PortChart.Exit
open PortChart.Exit.Chronicle PortChart.Exit.RoundState PortChart.Exit.RoundState.Rotor
open PortController (grand span)
open WordOrbit.Packed (previous old back onReal maskBack renew)
open WordRelative.Source Reopen Reopen.Gauge WordOrbit.Address
open WordRAM.Native.Low32.Salary.Carry (turns)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {x y z : Sheet F P}
  {H : Harvest F P} {routes : Nat→List Nat}
  {i j k d n : Nat} {w : Books P} {e : Step}
  {T : TensorBlocks.Table} {c : Cursor sc u}

open WordRelative (Tagged joined)
open WordRAM.Native (Enabled)
open WordRAM.Native.Low32.Salary.Carry (index face inside renewal shiftedP)
open WordOrbit.Packed (priorAxis)
open WordSize (mainAxis maxPrice)
variable {ls : List Nat} {f g : Nat→Int} {X Y : ParityPrice.Lex P} {L : Nat→Nat→Int} {W : Nat}

open WordGram WordRAM
open WordRAM.Native.Stitch (putAt)
open WordRAM.Native.Linear (Rule)
open WordRAM.Native.Consult.Roster (Slot)
open WordRAM.Native.Repack.Active (sources)
variable {V : Store} {M : Nat→Int} {m a b K : Nat} {dec : Coord→Option Nat}
  {A B : List Nat} {D : Nat→Nat} {v : Coord→Int} {z : Int}


open WordRAM.Native.Low32.Salary.Carry (ptr remaining)
def factorRows (H : Harvest F P) (u : Input F P) (D : Nat→Nat) (i : Nat) : Terms Nat :=
  [(i+1,sign H u i),(D (WordRAM.Native.Low32.Salary.Carry.ptr H u i),side H u i)]

def deltaCode (H : Harvest F P) (j : Nat) : Nat→Int := fun k=>2*H.shiftDigits (old H j) k

def Installed (sc : Scalars P) (H : Harvest F P) (M : Nat→Int) (V : Store)
    (dec : Coord→Option Nat) (m : Nat) (D : Nat→Nat) :=
  D 0=0 ∧ 0<m ∧
  ∀j<(reserve H.board).cs.length,
    Slot sc M V dec m (D (j+1)) (Reopen.Gauge.Word.delta H (old H j)) (deltaCode H j)

def adjusted (H : Harvest F P) (u : Input F P) (D : Nat→Nat) (M : Nat→Int) (i : Nat) :=
  sign H u i*M (i+1)+side H u i*M (D (ptr H u i))

theorem resetMain (a : H.Restart sc u routes)
    (prev : Slot sc M V dec m (i+1) (H.ledger.p (previous H u i)) (L (previous H u i)))
    (dir : Installed sc H M V dec m D) (mi : i<remaining H u) :
    (mainAxis sc).R ((accounts H u).p i) (adjusted H u D M i) := by
  rw [accounts,renewal a mi,shiftedP,adjusted,sign,side]
  by_cases real:i<span u
  · simp only [real,ite_true,Int.zero_mul,Int.add_zero]
    cases h:turns H i
    · simpa only [Bool.false_eq_true,ite_false,Int.one_mul] using prev.main
    simpa only [ite_true,Int.neg_mul,Int.one_mul] using (mainAxis sc).neg prev.main
  have bound : index u i < (reserve H.board).cs.length := by unfold index;unfold remaining at mi;omega
  have row := (dir.2.2 _ bound).main
  simp only [real,ite_false,Int.one_mul,ptr,face]
  cases e:inside H u i
  · simp only [Bool.false_eq_true,ite_false,Int.neg_mul,Int.one_mul]
    rw [show ∀x y:ParityPrice.Lex P,x-y=x+ -y by intros;grind]
    exact (mainAxis sc).add prev.main ((mainAxis sc).neg row)
  simpa only [ite_true,Int.one_mul] using (mainAxis sc).add prev.main row

theorem resetRule (en : Enabled T sc u x) (a : x.harvest.Restart sc u x.routes)
    (raw : Raw sc u x.harvest L) (cover : Covers dec (grand u))
    (prev : Slot sc M V dec m (i+1) (x.book.p (previous x.harvest u i)) (L (previous x.harvest u i)))
    (dir : Installed sc x.harvest M V dec m D) (mi : i<remaining x.harvest u)
    (bound : (mainAxis sc).Small K ((accounts x.harvest u).p i)) :
    Wrote sc M V dec m K (factorRows x.harvest u D i)
      ((accounts x.harvest u).p i) (moved x.harvest u L i) := by
  let H:=x.harvest
  have val:=resetMain (L:=L) a prev dir mi
  have key : D (ptr H u i)<m := by
    unfold ptr;split
    · rw [dir.1];exact dir.2.1
    · exact (dir.2.2 _ (by unfold remaining at mi;unfold index;omega)).live
  refine ⟨adjusted H u D M i,⟨?_,?_,?_,bound.bound val,?_,by decide,by decide⟩,by omega,?_,?_⟩
  · simp only [factorRows,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,implies_true]
    exact ⟨⟨prev.live,by unfold sign;repeat' first | split | decide⟩,
      ⟨key,by unfold side;repeat' first | split | decide⟩,trivial⟩
  · simp [factorRows,WordGram.row,adjusted,H]
  · intro q
    simp only [factorRows,combination,Int.add_zero,Int.one_mul]
    rw [prev.dig]
    by_cases real:i<span u
    · simp only [side,real,ite_true,Int.zero_mul,Int.add_zero]
      unfold embed moved;cases dec q <;>simp [side,real]
    have mark := (dir.2.2 (index u i) (by unfold index;unfold remaining at mi;omega)).dig q
    simp only [ptr,real,ite_false]
    rw [mark]
    unfold embed moved;cases dec q <;>simp [face,deltaCode]
  · intro q;unfold embed;cases e:dec q with
    | none=>exact Nat.zero_le _
    | some j=>exact (rollover en a raw mi).2 _ (cover _ _ e)
  · simpa only [putAt,ite_true] using val
  intro q;simp [putAt,embed]

#print axioms resetRule
end WordRoll
