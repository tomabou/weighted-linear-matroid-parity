import WordRollVisit
namespace WordRoll.Buckets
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


open WordRAM.Native.Low32.Salary.Carry (ptr remaining Controls marker turnSign polarity mem mask)
open WordRAM.Native.Dynamic (Feed Same)
open WordRAM.Native.Low32 (Const)
open WordWide (lit)
variable {J E : Native.File b} {h : Mem b}


open WordRAM.Native.Low32.Ingest (inc)
open WordRAM.Native.Low32.Salary.Carry (remaining Controls marker polarity mem)
variable {t l : Nat} {U : List Nat}
variable {S : WordTree.Masks} {ρ : Env b} {axis cnt : Expr} {p q : Nat}


open WordRAM.Native (Code TripleTable Run Tick)
open WordRAM.Native.Dynamic (Exact)
open WordRAM.Native.Linear (RoomFor)

open WordBootAuxCPU (atPC jumpAt)
open WordBootGate (save ownEnv)
open WordBootWeightInit (litAt)
open WordBootWeightAbs (compAt)
variable {r width f₀ s N : Nat} {σ : Ordinary.State b f₀} {C : Ordinary.Codec F f₀} {I : Native.InputROM b f₀} {rev : Bool}
  {ys : Terms Nat} {es : List (Expr×Expr)} {G Y₀ : Native.File b}

open Native (chosen Do)
open Ordinary (go next)

def test (rev : Bool) := Expr.add
  (.add (if rev then .zero else .reg .inner) (.mul (.reg (if rev then .labels else .scale)) (.reg .old)))
  (.reg .scale)
def gate (rev : Bool) (dest : Nat) : List Code := [.branch (test rev) (.reg .labels) (dest+27)]
def block (rev : Bool) (dest : Nat) := gate rev dest++body rev dest

theorem len (rev : Bool) (dest : Nat) : (block rev dest).length=27:=by
  unfold block;rw [List.length_append,bodyLen];rfl

def todo (rev : Bool) (i n : Nat) := if rev then i else n-i

theorem expression (reg : ReadyAt J m i n N) (bound : rev=false → i≤n) :
    Eval J.main J.env (test rev) ((todo rev i n : Int)+ -1) 7 := by
  have a:=reg.const
  cases rev
  · have le:=bound rfl
    have eq : ((todo false i n : Int))=n+ -1*(i:Int):=by unfold todo;simp;omega
    rw [eq]
    have mult:=Eval.mul (h:=J.main) (var_read a.neg) (var_read reg.src) (reg.src.small.down (by omega))
    have u:=Eval.add (var_read reg.count) mult (reg.count.small.down (by omega))
    exact .add u (var_read a.neg) (by have s:=a.space;have k:=reg.count.small;unfold WordRAM.Fits;unfold Small at s k;omega)
  have eq : ((todo true i n : Int))=0+1*(i:Int):=by simp [todo]
  rw [eq]
  have mult:=Eval.mul (h:=J.main) (var_read a.one) (var_read reg.src) (reg.src.small.down (by omega))
  have u:=Eval.add .zero mult (reg.src.small.down (by omega))
  exact .add u (var_read a.neg) (by have s:=a.space;have k:=reg.src.small;unfold WordRAM.Fits;unfold Small at s k;omega)

theorem guard (front tail : List Code) (pc : Small b front.length)
    (reg : ReadyAt J m i n N) (bound : rev=false→i≤n) :
    Tick C I (front++block rev front.length++tail) (atPC σ J front.length)
      (.step (atPC σ J (if todo rev i n=0 then front.length+27 else front.length+1))) 12 := by
  let price := (todo rev i n : Int)+ -1
  have t : Tick C I (front++block rev front.length++tail) (atPC σ J front.length)
      (chosen (go σ front.length) J price 1 (front.length+27)) 12 := by
    unfold Native.Tick Native.fetch atPC
    change Do C I (go σ front.length) J ((front++block rev front.length++tail).getD (idx b front.length).val _) _ _
    have e := WordBootCell.embedded front (block rev front.length) tail 0 (by rw [len];decide)
    rw [Nat.add_zero] at e
    rw [idx_eq pc,e]
    exact .branch (expression reg bound) (var_read reg.const.one)
  have eq : chosen (go σ front.length) J price 1 (front.length+27)=
      .step (atPC σ J (if todo rev i n=0 then front.length+27 else front.length+1)) := by
    have truth : price<0 ↔ todo rev i n=0 := by unfold price;omega
    unfold chosen atPC Ordinary.next go
    rw [idx_eq pc]
    by_cases e : todo rev i n=0 <;>simp [truth,e]
  rw [eq] at t;exact t

def rate (r width N m : Nat) := 2200+32*N+Native.Dynamic.fee r width m 3
theorem rateMono (le : m≤s) : rate r width N m ≤ rate r width N s := by
  unfold rate Native.Dynamic.fee insertCost layerCost offFee
  have := Nat.mul_le_mul_right
    ((1+1+1+entryFee 3+1)+(1+1+1+entryFee 3+1)+3) le
  exact Nat.add_le_add_left (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _) _) _

theorem iterate (front tail : List Code) (pc : Small b (front.length+26))
    (tab : TripleTable J V M m r width K)
    (reg : ReadyAt J m i n N) (list : Present J.main D N)
    (step : Walks rev i j) (sm : Small b (m+1)) (sj : Small b j)
    (see : Eval J.main J.env (choice rev) q t) (fee : t≤31+32*N)
    (feed : Feed (save J .seen q) (operands rev) ys)
    (rule : Rule V M m K 1 ys 1 1 z v) (room : RoomFor b 3 1 K width 1 1)
    (keep : rev=false→i<n) :
    ∃E a,Run C I (front++block rev front.length++tail) (atPC σ J front.length) (.step (atPC σ E front.length)) a ∧
      a≤rate r width N m ∧
      TripleTable E (putAt V m v) (putAt M m z) (m+1) r width K ∧ ReadyAt E (m+1) j n N ∧
      Present E.main (putAt D q m) N ∧ Preserves J.main E.main := by
  have hold : todo rev i n≠0:=by cases rev <;>simp [todo,Walks] at * <;>omega
  have t0:=guard (C:=C) (I:=I) (σ:=σ) (rev:=rev) front tail (pc.down (by omega)) reg
    (fun no=>Nat.le_of_lt (keep no))
  rw [ite_eq_right hold] at t0
  have l1 : (front++gate rev front.length).length=front.length+1:=by rw [List.length_append];rfl
  obtain ⟨E,a,t1,y,tb,g,l,p⟩:=visit (C:=C) (I:=I) (σ:=σ) (front++gate rev front.length) tail
    (pc.down (by rw [l1])) front.length tab reg list step sm sj see feed rule room
  rw [l1] at t1
  simp only [block,List.append_assoc] at t0 t1 ⊢
  exact ⟨E,_,.more t0 t1,by unfold rate;omega,tb,g,l,p⟩

#print axioms iterate
end WordRoll.Buckets
