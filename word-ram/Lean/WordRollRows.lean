import WordRollCarry
import WordRepackTransfer
import WordLinearUpdate
import WordThreadRoster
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

def embed (dec : Coord→Option Nat) (f : Nat→Int) (c : Coord) := ((dec c).map f).getD 0

def Covers (dec : Coord→Option Nat) (n : Nat) := ∀c j,dec c=some j → j<n

theorem inherited (s : Slot sc M V dec m (D (previous H u i)) X f)
    (room : i<n) :
    Slot sc (M ∘ sources H u D) (V ∘ sources H u D) dec (n+1) (i+1) X f :=
  ⟨by omega,s.main,s.dig⟩

def Wrote (sc : Scalars P) (M : Nat→Int) (V : Store) (dec : Coord→Option Nat)
    (m K : Nat) (ys : Terms Nat) (X : ParityPrice.Lex P) (f : Nat→Int) :=
  ∃z,Rule V M m K 1 ys 1 1 z (embed dec f) ∧
    Slot sc (putAt M m z) (putAt V m (embed dec f)) dec (m+1) m X f

def addRows (a b : Nat) : Terms Nat := [(a,1),(b,1)]

theorem combine (x : Slot sc M V dec m a X f) (y : Slot sc M V dec m b Y g)
    (p : (mainAxis sc).Small K (X+Y)) (sz : ∀i<n,(f i+g i).natAbs≤16) (cover : Covers dec n) :
    Wrote sc M V dec m K (addRows a b) (X+Y) (fun j=>f j+g j) := by
  have rel := (mainAxis sc).add x.main y.main
  refine ⟨M a+M b,⟨?_,?_,?_,p.bound rel,?_,by decide,by decide⟩,by omega,?_,?_⟩
  · simp [addRows,x.live,y.live]
  · simp [addRows,WordGram.row]
  · intro d;rw [show combination V (addRows a b) d=V a d+V b d by simp [addRows,combination]]
    rw [x.dig,y.dig];unfold embed;cases dec d <;>simp
  · intro d;unfold embed;cases e: dec d with
    | none=>exact Nat.zero_le _
    | some i=>exact sz _ (cover _ _ e)
  · simpa only [putAt,ite_true] using rel
  intro d; simp [putAt,embed]

theorem below (en : Enabled T sc u (contactAt c).x) (re : Reach T sc u (after c))
    (input : WordSize.Axis.Integers sc u W) (raw : Raw sc u (contactAt c).x.harvest L)
    (member : e∈(schedule c).rows) (part : (A++B).Sublist (tags e.2))
    (xA : Slot sc M V dec m a (price (due (contactAt c).x.harvest) A) (subtotal L A))
    (xB : Slot sc M V dec m b (price (due (contactAt c).x.harvest) B) (subtotal L B))
    (cover : Covers dec (grand u)) (cap : grand u*(maxPrice u W+maxPrice u W)≤K) :
    Wrote sc M V dec m K (addRows a b) (price (due (contactAt c).x.harvest) (A++B)) (subtotal L (A++B)) := by
  have sum : subtotal L (A++B) = fun j=>subtotal L A j+subtotal L B j := by
    funext i;simp [subtotal,List.sum_append]
  have cost := (mainBound en re input member part).mono cap
  rw [ParityOptimal.price_append] at cost ⊢
  rw [sum]
  apply combine xA xB cost _ cover
  intro j mj
  have small := (allDigits en re raw member mj).2 _ part
  rw [sum] at small
  exact Nat.le_trans small (by decide)

theorem atom (en : Enabled T sc u (contactAt c).x) (re : Reach T sc u (after c))
    (input : WordSize.Axis.Integers sc u W) (raw : Raw sc u (contactAt c).x.harvest L)
    (member : e∈(schedule c).rows) (part : [i].Sublist (tags e.2))
    (xA : Slot sc M V dec m (2*i+1) ((contactAt c).x.book.p (2*i)) (L (2*i)))
    (xB : Slot sc M V dec m (2*i+2) ((contactAt c).x.book.p (2*i+1)) (L (2*i+1)))
    (cover : Covers dec (grand u)) (cap : grand u*(maxPrice u W+maxPrice u W)≤K) :
    Wrote sc M V dec m K (addRows (2*i+1) (2*i+2)) (due (contactAt c).x.harvest i) (subtotal L [i]) := by
  have sum : subtotal L [i] = fun j=>L (2*i) j+L (2*i+1) j := by
    funext i;simp [subtotal]
  have cost := (mainBound en re input member part).mono cap
  rw [price,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil,
    show ∀ x:ParityPrice.Lex P,x+0=x by intros;grind] at cost
  rw [sum]
  apply combine xA xB cost _ cover
  intro j mj
  have small := (allDigits en re raw member mj).2 _ part
  rw [sum] at small
  exact Nat.le_trans small (by decide)
#print axioms atom
#print axioms below
end WordRoll
