import PortRecordPins

/-! End-to-end bank sort on an ordinary compact list. The physical
inputs have no hidden arrays of powers, keys, leaves or parent links.
The cost includes every write and the entire installation stream. -/
namespace PortRecordScale
open Lean.Grind ParityCode ParityMachine PortRecordArena
open PortChart hiding key
open PortDeadlineMerge (key)
open PeelArray (Block)

def sort (l r : Nat) := preload l r ;;ₚ sortCmd

def price (n k : Nat) :=
  let a := width n
  let d := log n+1
  64*a+36+((40*(a-1)+19)+((44*a+1)+(4*(4*a-1)+1))+(2*a*(28*d+20)+1)+
    ((28*d+17)*k+3))

def output (x : Ctrl F P) (n : Nat) := x.index 97+18*width n
def ptr (x : Ctrl F P) (i : Nat) := x.index 23+2*i

variable {F P : Type} {x y z : Ctrl F P} {n k l r : Nat} {xs ys : List Nat}

theorem price_eq (x : Ctrl F P) (n k : Nat) :
    64*width n+36+(zone n x).fee k=price n k := by
  unfold Zone.fee Zone.setupFee Zone.bootFee Zone.streamFee
  rw [costSpan,size,Nat.mul_comm (width n) 2]
  rfl

structure Done [LE P] (x z : Ctrl F P) (n : Nat) (xs ys : List Nat) : Prop where
  keep : ∀ i, i<59 ∨ 100≤i ∧ i<x.index 97 → z.index i=x.index i
  vals : ∀ i, i<x.index 97+12*width n ∨ output x n≤i → z.value i=x.value i
  field : z.field=x.field
  result : z.result=x.result
  finish : z.index 85=output x n+xs.length
  block : Block z.index (output x n) ys
  perm : ys.Perm (xs.map (ptr x))
  ordered : ys.Pairwise (fun a b => key z a≤key z b)
  initial : ys.Pairwise (fun a b => key x a≤key x b)

variable [LE P]

theorem Done.total (h : Done x z n xs ys) : ys.length=xs.length := by
  simpa using! h.perm.length_eq

theorem Done.room (h : Done x z n xs ys) (b : Source x n l r xs) :
    x.index 97≤output x n ∧ output x n≤z.index 85 ∧ z.index 85≤x.index 97+296*n := by
  have := extent b.positive
  have := b.lengthOK
  rw [h.finish]
  unfold output
  omega

theorem Done.endpoint (h : Done x z n xs ys) (b : Source x n l r xs) (m : k∈xs) :
    100≤ptr x k ∧ ptr x k+1<x.index 97 ∧ z.index (ptr x k)=x.index (ptr x k) ∧
    z.index (ptr x k+1)=x.index (ptr x k+1) ∧ key z (ptr x k)=key x (ptr x k) := by
  have bound := b.small k m
  have lo := b.base
  have extra := b.arena
  unfold ptr
  refine ⟨by omega,by omega,h.keep _ (by omega),h.keep _ (by omega),?_⟩
  unfold key
  rw [h.vals _ (by omega),h.vals _ (by omega)]

theorem done (m : Local x y) (p : (zone n x).Begin y xs)
    (out : y.index 85=(zone n x).endKey) (s : (zone n x).Sorted y z xs ys) :
    Done x z n xs ys := by
  have end' : y.index 85=output x n := out.trans (stop n x)
  refine ⟨?_,?_,s.field.trans m.field,s.result.trans m.result,
    by rw [s.finish,end'],by rw [←end'];exact s.array,s.perm,s.ordered,?_⟩
  · intro i small
    rcases small with low|⟨hi,mid⟩
    · exact (s.low _ (by omega)).trans (m.keep i (.inl low))
    exact (s.mem i hi (.inl mid)).trans (m.keep i (by omega))
  · intro i f
    rw [s.prices _ ?_,m.value]
    rw [stop]
    exact f
  · simpa only [key,m.value] using! s.original p

variable [Field F] [DecidableEq F] [IntModule P] [DecidableLE P] [Std.IsLinearOrder P]
  {sc : Scalars P} {u : Input F P}

theorem sourceSort (b : Source x n l r xs) :
    ∃ z ys, Runs sc u (sort l r) x z (price n xs.length) ∧ Done x z n xs ys := by
  obtain ⟨y,t,m,p,out⟩ := launch (sc:=sc) (u:=u) b
  obtain ⟨z,ys,f,s⟩ := Zone.sort (sc:=sc) (u:=u) p
  have v := t.seq f
  rw [price_eq] at v
  exact ⟨z,ys,v,done m p out s⟩

#print axioms price_eq
#print axioms Done.total
#print axioms Done.room
#print axioms Done.endpoint
#print axioms done
#print axioms sourceSort

end PortRecordScale
