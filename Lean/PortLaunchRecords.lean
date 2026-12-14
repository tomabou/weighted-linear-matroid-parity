import PortLaunchAligned

/-! Endpoint-record ABI for the first physical scan. The left half
of the former compaction bank is never overwritten. The right half
holds two-index/two-value records for all names less than N/2, even
with holes, so that label -> pointer, and pointer -> label, are direct.
No tree node or continuation may use this interval during the scan. -/
namespace PortLaunch.Records
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open TensorBlocks (Table)

def ptr (p i : Nat) := p + 2*i
def tag (k : Nat) := if k%2=0 then k/4+1 else k/2

variable {F P : Type} {x y z : Ctrl F P} {p N k d i : Nat}

structure Frame (p N : Nat) (x z : Ctrl F P) : Prop where
  ix : ∀ l, l<10 ∨ 24≤l → l<p ∨ p+N≤l → z.index l=x.index l
  val : ∀ l, l<p ∨ p+N≤l → z.value l=x.value l
  field : z.field=x.field
  result : z.result=x.result

structure Loaded (p N : Nat) (z : Ctrl F P) : Prop where
  base : z.index 23 = p
  kind : ∀ i, 2*i<N → z.index (ptr p i) = i/2+1
  name : ∀ i, 2*i+1<N → z.index (ptr p i+1) = i
  main : ∀ i, 2*i<N → z.value (ptr p i) = z.value (16+N+2*i)
  aux : ∀ i, 2*i+1<N → z.value (ptr p i+1) = z.value (16+N+2*i+1)

structure Cursor (p N : Nat) (x y : Ctrl F P) (k d i : Nat) : Prop where
  frame : Frame p N x y
  known : ∀ l, l<k → y.index (p+l)=tag l ∧ y.value (p+l)=x.value (16+N+l)
  high : 16+3*N ≤ p
  low : 27 ≤ p
  width : y.index 1=N
  price : y.index 17=16+N+k
  dest : y.index 18=p+k
  block : y.index 19=d
  label : y.index 20=i
  step : y.index 22=k
  base : y.index 23=p

theorem Frame.set (a : Frame p N x y) (ok : (10≤k ∧ k<24) ∨ (p≤k ∧ k<p+N))
    (v : Nat) : Frame p N x (setI y k v) :=
  ⟨fun l b c => (set_ne _ _ (by omega)).trans (a.ix l b c),a.val,a.field,a.result⟩

theorem Frame.price (a : Frame p N x y) (lo : p≤k) (hi : k<p+N)
    (v : P) : Frame p N x (setV y k v) :=
  ⟨a.ix,fun l b => Eq.trans (ite_eq_right (by omega)) (a.val l b),a.field,a.result⟩

theorem Cursor.loaded (c : Cursor p N x y N d i) : Loaded p N y := by
  refine ⟨c.base,?_,?_,?_,?_⟩
  · intro j h
    rw [ptr,(c.known _ h).1,tag,ite_eq_left (by omega)];omega
  · intro j h
    rw [ptr,Nat.add_assoc,(c.known _ h).1,tag,ite_eq_right (by omega)];omega
  · intro j h
    have hi := c.high
    rw [ptr,(c.known _ h).2,c.frame.val _ (by omega)]
  intro j h
  have hi := c.high
  rw [ptr,Nat.add_assoc,(c.known _ h).2,←Nat.add_assoc,c.frame.val _ (by omega)]

def write (s : Nat) : Cmd := block [
  .save 18 s,.subW (.ptr 18) (.ptr 18) (.ptr 18),.addW (.ptr 18) (.ptr 17) (.ptr 18),
  .inc 17,.inc 18,.inc 22]

def putWord (y : Ctrl F P) (dst src a : Nat) :=
  setI (setI (setI (setV (setI y dst a) dst (y.value src)) 17 (src+1))
    18 (dst+1)) 22 (y.index 22+1)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P}

set_option maxHeartbeats 1200000

theorem writeOk (sc : Scalars P) (u : Input F P) (y : Ctrl F P)
    (s : Nat) (big : 27 ≤ y.index 18) (far : y.index 17 < y.index 18) :
    Runs sc u (write s) y (putWord y (y.index 18) (y.index 17) (y.index s)) 6 := by
  let ops : List Atom := [.save 18 s,.subW (.ptr 18) (.ptr 18) (.ptr 18),
    .addW (.ptr 18) (.ptr 17) (.ptr 18),.inc 17,.inc 18,.inc 22]
  have e : after sc y ops = putWord y (y.index 18) (y.index 17) (y.index s) := by
    refine ctrlEq ?_ rfl rfl ?_ rfl
    · intro l
      simp only [ops,after,act,putWord,Adr.atReg,setI,setV,put,
        ite_eq_right (show 17≠y.index 18 by omega),ite_eq_right (show 18≠y.index 18 by omega),
        ite_eq_right (show 22≠y.index 18 by omega),ite_eq_right (show 22≠17 by decide),
        ite_eq_right (show 22≠18 by decide),ite_eq_right (show 18≠17 by decide)]
    funext l
    simp only [ops,after,act,putWord,Adr.atReg,setI,setV,put,
      ite_eq_right (show 17≠y.index 18 by omega),ite_eq_right (show 18≠y.index 18 by omega),
      ite_eq_right (show y.index 17≠y.index 18 by omega)]
    split <;> grind
  rw [←e]
  exact straight sc u y ops

#print axioms Frame.set
#print axioms Frame.price
#print axioms Cursor.loaded
#print axioms writeOk

end PortLaunch.Records
