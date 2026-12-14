import PortRecordMaterial

/-! The commit-independent form of a sorted bank. A real tree pointer,
all sorted endpoint pointers, the exact physical duplicate-free input
permutation and a logarithmic depth certificate coexist on one tape. -/
namespace PortRecordScale
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key
open PortIndexPhysical (Resident)
open PortDeadlineMerge (key)
open FiveScanIndex (Tree Good items)
open PeelArray (Block)

structure Assembled [LE P] (x z : Ctrl F P) (n : Nat) (xs ys : List Nat)
    (f : Nat → Nat) (t : Tree Nat Nat) : Prop where
  keep : ∀ i, i<59 ∨ 100≤i ∧ i<x.index 97 → z.index i=x.index i
  vals : ∀ i, i<x.index 97+12*width n ∨ output x n≤i → z.value i=x.value i
  field : z.field=x.field
  result : z.result=x.result
  perm : ys.Perm (xs.map (ptr x))
  ordered : ys.Pairwise (fun a b => key z a≤key z b)
  original : ys.Pairwise (fun a b => key x a≤key x b)
  array : Block z.index (output x n) ys
  cell : z.index 60=rootCell x n xs.length
  live : Resident (rootCell x n xs.length) f z.index t (z.index (z.index 60))
  good : Good f t
  nodes : items t=ys
  height : FiveScanIndex.depth t≤xs.length.log2+1

def install (l r : Nat) := sort l r ;;ₚ build l r

variable {F P : Type} {x y z : Ctrl F P} {n k l r : Nat} {xs ys : List Nat}
  {f : Nat → Nat} {t : Tree Nat Nat} [LE P]

omit [LE P] in
theorem Source.geometry (b : Source x n l r xs) :
    100≤x.index 97 ∧ x.index 97≤output x n ∧
      output x n+xs.length≤rootCell x n xs.length ∧
      rootCell x n xs.length+2*xs.length+4<x.index 97+6*x.index 1 := by
  have := b.lengthOK
  obtain ⟨lo,hi⟩ := extent b.positive
  have := b.base
  have := b.arena
  have := b.dim
  unfold rootCell output
  omega

theorem Done.assemble (s : Done x y n xs ys) (b : Source x n l r xs)
    (a : Built y z f ys t) : Assembled x z n xs ys f t := by
  obtain ⟨lo,mid,_,_⟩ := b.geometry
  have end' := s.finish
  have len := s.total
  have base : y.index 85+4*ys.length=rootCell x n xs.length := by unfold rootCell;omega
  refine ⟨fun i h => (a.keep i (by omega)).trans (s.keep i h),
    fun i h => (congrFun a.vals i).trans (s.vals i h),
    a.field.trans s.field,a.result.trans s.result,s.perm,?_,s.initial,?_,
    a.cell.trans base,base ▸ a.live,a.good,a.nodes,?_⟩
  · simpa only [key,a.vals] using! s.ordered
  · exact s.block.copy (fun _ _ _ => a.keep _ (by omega))
  rw [←len];exact a.height

variable [Field F] [DecidableEq F] [IntModule P] [DecidableLE P] [Std.IsLinearOrder P]
  {sc : Scalars P} {u : Input F P}

theorem assembled (b : Source x n l r xs)
    (blocks : ∀ i∈xs, x.index (ptr x i)=f (ptr x i)+1) :
    ∃ z ys t, Runs sc u (install l r) x z (price n xs.length+(183*xs.length+17)) ∧
      Assembled x z n xs ys f t := by
  obtain ⟨y,ys,p,s⟩ := sourceSort (sc:=sc) (u:=u) b
  obtain ⟨z,t,q,a⟩ := s.material (sc:=sc) (u:=u) b blocks
  exact ⟨z,ys,t,p.seq q,s.assemble b a⟩

#print axioms Source.geometry
#print axioms Done.assemble
#print axioms assembled

end PortRecordScale
