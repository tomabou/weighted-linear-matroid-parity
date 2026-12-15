import WordRollReady
import WordRollStrip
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

open Native.Repack.Strip (blank code fee)
open Native.Low32.Salary.Roster (PackedRoll)
open WordRAM.Alias (Registry)

def liftRows {α : Type} [Zero α] (f : Nat→α) : Nat→α
  | 0=>0
  | i+1=>f i
def liftID (D : Nat→Nat) (i : Nat) := D i+1

theorem shifted {α : Type} [Zero α] (f : Nat→α) (D : Nat→Nat) (H : Harvest F P) (u : Input F P) :
    blank (f ∘ sources H u D)= liftRows f ∘ sources H u (liftID D) := by
  funext i
  cases i <;>rfl

theorem retain {h g : Mem b} (r : Registry h (fun _=>0) (fun _=>0) 1 m)
    (eq : g .label=h .label) : Registry g (fun _=>0) (fun _=>0) 1 m := by
  refine ⟨r.slots,?_,fun _ _ _=>by omega,fun _ _ _=>by omega⟩
  intro t lo hi;unfold WordRAM.get;rw [eq];exact r.flags _ lo hi

theorem emptySlot (sc : Scalars P) (M : Nat→Int) (V : Store) (dec : Coord→Option Nat) :
    Slot sc (liftRows M) (liftRows V) dec 1 0 0 (fun _=>0) := by
  refine ⟨by decide,(mainAxis sc).zero,?_⟩
  intro d;cases dec d <;> rfl

theorem erase (front tail : List Code) (pc : Small b (front.length+1))
    (packed : PackedRoll G J c D L dec V M r width K) :
    ∃E,Run C I (front++code++tail) (atPC σ J front.length)
      (.step (atPC σ E (front.length+2))) (fee r width (remaining (contactAt c).x.harvest u+1)) ∧
      PackedRoll G E c (liftID D) L dec (liftRows V) (liftRows M) r width K := by
  obtain ⟨E,t,data,eq,keep⟩:=Native.Repack.Strip.two (C:=C) (I:=I) (σ:=σ)
    front tail pc packed.tab packed.labels
  rw [shifted,shifted] at data
  have a (p i j : Nat) : WordRAM.get E.main .gram p i j=WordRAM.get J.main .gram p i j := by
    unfold WordRAM.get;rw [keep.keep]
  exact ⟨E,t,⟨(a _ _ _).trans packed.width,(a _ _ _).trans packed.cuts,(a _ _ _).trans packed.size⟩,
    by rw [eq];exact packed.labels,data,
    fun i mi=>⟨(packed.old _ mi).live,(packed.old _ mi).main,(packed.old _ mi).dig⟩,
    fun p sp ne i j=>(a _ _ _).trans (packed.pages _ sp ne i j),
    ⟨fun i mi=>(a _ _ _).trans (packed.controls.mark i mi),
      fun i mi=>(a _ _ _).trans (packed.controls.turn i mi),
      fun i mi=>(a _ _ _).trans (packed.controls.shift i mi)⟩,
    fun i mi j mj=>(a _ _ _).trans (packed.mask i mi j mj),
    fun i mi=>(a _ _ _).trans (packed.tip i mi),
    ⟨data,retain packed.bank.tags keep.main,retain packed.bank.aux keep.aux⟩⟩


def revalueFree (p : Nat) := code++revalue (p+2)
def freeBound (n N R width a : Nat) := fee R width (a+1)+bound n N R width a
theorem freeLen (p : Nat) : (revalueFree p).length=90:=by
  unfold revalueFree;rw [List.length_append,revalueLen];rfl

theorem recoverFree (front tail : List Code) (pc : Small b (front.length+89))
    (job : Job T c L dec b W K width)
    (packed : PackedRoll G J c D L dec V M r width K)
    (cap : maxPrice u W≤K)
    (room : RoomFor b 2 1 K width 1 1)
    (size : Small b (finishAt (contactAt c).x.harvest u+1)) :
    let H:=(contactAt c).x.harvest
    ∃E a,Run C I (front++revalueFree front.length++tail) (atPC σ J front.length)
       (.step (atPC σ E (front.length+90))) a ∧
      a≤freeBound (grand u) (cuts H) r width (remaining H u) ∧ Revalued c G E L dec r width K := by
  have len : (front++code).length=front.length+2:=by rw [List.length_append];rfl
  obtain ⟨A,exec,entry⟩:=erase (C:=C) (I:=I) (σ:=σ) front (revalue (front.length+2)++tail)
    (pc.down (by omega)) packed
  obtain ⟨E,a,t,bill,ok⟩:=recover (C:=C) (I:=I) (σ:=σ) (front++code) tail
    (pc.down (by rw [len])) job entry (emptySlot sc M V dec) cap room size
  rw [len] at t
  simp only [revalueFree,List.append_assoc] at exec t ⊢
  exact ⟨E,_,exec.append t,Nat.add_le_add_left bill _,ok⟩

#print axioms recoverFree
end WordRoll.Buckets
