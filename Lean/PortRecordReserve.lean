import PortRecordLanes

/-! Four words of input are enough in addition to the live arrays:
the dimension at 1, payload base at 23, free floor at 97 and
a compact class interval delimited by two caller-selected registers. -/
namespace PortRecordScale
open ParityCode PortRecordArena
open PeelArray (Block)

variable {F P : Type} {x y : Ctrl F P} {n l r : Nat} {xs : List Nat}

def zone (n : Nat) (x : Ctrl F P) : Zone :=
  ⟨x.index 23,x.index 97,x.index 97+4*width n,x.index 97+12*width n,log n⟩

theorem size (n : Nat) (x : Ctrl F P) : (zone n x).size=width n*2 := by
  change 2^(log n+1)=_
  exact Nat.pow_succ _ _

theorem stop (n : Nat) (x : Ctrl F P) :
    (zone n x).endKey=x.index 97+18*width n := by
  unfold Zone.endKey PortRecordStride.addr
  rw [size]
  change x.index 97+12*width n+3*(width n*2)=_
  omega

theorem costSpan (n : Nat) (x : Ctrl F P) :
    (zone n x).extent=4*width n-1 := by
  change 2^(log n+1+1)-1=_
  rw [Nat.pow_succ,Nat.pow_succ]; unfold width;omega

structure Source (x : Ctrl F P) (n l r : Nat) (xs : List Nat) : Prop where
  positive : 0<n
  dim : x.index 1=64*n
  base : 100≤x.index 23
  arena : x.index 23+64*n≤x.index 97
  left : l<59
  right : r<59
  low : 100≤x.index l
  high : x.index r≤x.index 97
  length : x.index l+xs.length=x.index r
  block : Block x.index (x.index l) xs
  ordered : xs.Pairwise (· < ·)
  small : ∀ i∈xs, i<8*n

theorem Source.separated (b : Source x n l r xs) : (zone n x).Separated := by
  have hi := b.arena
  obtain ⟨lo,up⟩ := extent b.positive
  refine ⟨b.base,?_,?_,?_⟩
  · rw [size]
    change x.index 23+2*(width n*2)≤x.index 97
    omega
  · rw [costSpan]
    change x.index 97+(4*width n-1)≤x.index 97+4*width n
    omega
  · change x.index 97+4*width n+4*(2^(log n+1)-1)≤x.index 97+12*width n
    rw [Nat.pow_succ]
    change x.index 97+4*width n+4*(width n*2-1)≤_
    omega

theorem Source.sizeOK (b : Source x n l r xs) {i : Nat} (m : i∈xs) :
    i<(zone n x).size := by
  have := b.small _ m
  rw [size]
  have := (extent b.positive).1
  omega

theorem Source.lengthOK (b : Source x n l r xs) : xs.length ≤ 8*n := by
  suffices aux : ∀ ys : List Nat, ∀ k, k≤8*n → (∀ i∈ys, k≤i ∧ i<8*n) →
      ys.Pairwise (· < ·) → k+ys.length≤8*n by
    simpa using! aux xs 0 (Nat.zero_le _) (fun i h => ⟨Nat.zero_le _,b.small i h⟩) b.ordered
  intro ys
  induction ys with
  | nil => intro k h _ _;simpa using! h
  | cons i ys ih =>
    intro k le hit pw
    obtain ⟨l,r⟩ := hit i List.mem_cons_self
    obtain ⟨a,t⟩ := List.pairwise_cons.mp pw
    have m := ih (i+1) r (fun j h => ⟨a j h,(hit j (List.mem_cons_of_mem _ h)).2⟩) t
    rw [List.length_cons];omega

#print axioms size
#print axioms stop
#print axioms costSpan
#print axioms Source.separated
#print axioms Source.sizeOK
#print axioms Source.lengthOK

end PortRecordScale
