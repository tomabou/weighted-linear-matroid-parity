import PortRecordSeal

/-! A frozen bank is described without referring to any scratch
register. Subsequent builders can be run using the same command
without changing any earlier bank. -/
namespace PortRecordBank
open Lean.Grind ParityCode
open PortRecordScale (width)
open PortDeadlineMerge (key)
open PortIndexPhysical (Resident)
open FiveScanIndex (Tree Good items depth)
open PeelArray (Block)

def top (R n : Nat) := R+6*(64*n)
def strip (R n : Nat) := R+18*width n
def cell (R n k : Nat) := strip R n+5*k
def point (p i : Nat) := p+2*i

structure Fixed (R : Nat) (x y : Ctrl F P) : Prop where
  keep : ∀ i, i<58 ∨ 100≤i ∧ i<R → y.index i=x.index i
  vals : ∀ i, i<R → y.value i=x.value i
  field : y.field=x.field
  result : y.result=x.result

structure Image [LE P] (z : Ctrl F P) (n R p : Nat) (xs : List Nat)
    (f : Nat → Nat) (t : Tree Nat Nat) : Prop where
  low : 100≤R
  small : ∀ i∈xs, 100≤point p i ∧ point p i+1<R
  room : strip R n+xs.length≤cell R n xs.length ∧ cell R n xs.length+4<top R n
  ptr : z.index (top R n-1)=z.index (cell R n xs.length)
  base : z.index (top R n-2)=strip R n
  length : z.index (top R n-3)=xs.length
  address : z.index (top R n-4)=cell R n xs.length
  data : Block z.index (strip R n) (items t)
  perm : (items t).Perm (xs.map (point p))
  ordered : (items t).Pairwise (fun a b => key z a≤key z b)
  live : Resident (top R n-4) f z.index t (z.index (top R n-1))
  good : Good f t
  height : depth t≤xs.length.log2+1

variable {F P : Type} {x y z : Ctrl F P} {n k p R S : Nat} {xs : List Nat}
  {f : Nat → Nat} {t : Tree Nat Nat}

theorem Fixed.join (a : Fixed R x y) (b : Fixed S y z) (le : R≤S) : Fixed R x z :=
  ⟨fun i h => (b.keep i (by omega)).trans (a.keep i h),
    fun i h => (b.vals i (by omega)).trans (a.vals i h),
    b.field.trans a.field,b.result.trans a.result⟩

variable [LE P]

theorem Image.size (h : Image x n R p xs f t) : (items t).length=xs.length := by
  simpa using! h.perm.length_eq

theorem Image.present (h : Image x n R p xs f t) {a : Nat} (m : a∈items t) :
    100≤a ∧ a+1<R := by
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp (h.perm.mem_iff.mp m)
  exact h.small _ mi

theorem Image.next (h : Image x n R p xs f t) (v : Fixed S x y)
    (space : top R n≤S) : Image y n R p xs f t := by
  have lo := h.low
  have k := h.size
  have begin : R≤strip R n := Nat.le_add_right _ _
  obtain ⟨a,b⟩ := h.room
  have equal (i) (m : i∈items t) : key y i=key x i := by
    obtain ⟨l,u⟩ := h.present m
    unfold key;rw [v.vals i (by omega),v.vals _ (by omega)]
  refine ⟨lo,h.small,h.room,?_,?_,?_,?_,?_,h.perm,?_,?_,h.good,h.height⟩
  · rw [v.keep _ (by omega),v.keep _ (by omega),h.ptr]
  · rw [v.keep _ (by omega),h.base]
  · rw [v.keep _ (by omega),h.length]
  · rw [v.keep _ (by omega),h.address]
  · exact h.data.copy (fun i _ _ => v.keep _ (by omega))
  · exact h.ordered.imp_of_mem (by intro i j mi mj le;rw [equal i mi,equal j mj];exact le)
  rw [v.keep _ (by omega)]
  exact h.live.transport (fun i _ _ => v.keep _ (by omega))

#print axioms Fixed.join
#print axioms Image.size
#print axioms Image.present
#print axioms Image.next

end PortRecordBank
