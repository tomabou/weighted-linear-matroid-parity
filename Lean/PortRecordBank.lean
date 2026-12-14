import PortRecordFrozen

/-! Full-bank physical ABI. The only mutable low word before the
sorter itself is 58, which snapshots the input free floor. The output
has a checked contiguous root, array base and cardinality and moves
the floor by exactly 6*N, independent of class sizes. -/
namespace PortRecordBank
open Lean.Grind ParityCode ParityMachine PortChart
open PortRecordScale (Source ptr)
open TensorBlocks (Table)
open PortBill (physical)
open PortScanTariff (packet)

def note : List Atom := [.mov 58 97]
def program (l r : Nat) := block note ;;ₚ PortRecordScale.install l r ;;ₚ freeze l r
def cost (n k : Nat) := 1+(PortRecordScale.price n k+(183*k+17)+(9*k+9*(64*n)+17))

variable {F P : Type} {x y z : Ctrl F P} {n k l r : Nat} {xs : List Nat}
  {f : Nat → Nat}

theorem pay (t : Table) (hn : 0<n) (hk : k≤8*n) :
    cost n k≤3*physical n*packet t n := by
  have h := PortRecordScale.tariff t hn hk
  have basic := Nat.mul_le_mul_left (physical n) (show 68≤packet t n by unfold packet;omega)
  have room : 183*k+17+(9*k+9*(64*n)+17)+1≤physical n*packet t n := by
    refine Nat.le_trans ?_ basic;unfold PortBill.physical;omega
  rw [Nat.mul_assoc 2] at h
  rw [Nat.mul_assoc 3]
  unfold cost
  omega

theorem memo (b : Source x n l r xs) (left : l<58) (right : r<58)
    (blocks : ∀ i∈xs, x.index (ptr x i)=f (ptr x i)+1) :
    let a := setI x 58 (x.index 97)
    Fixed (x.index 97) x a ∧ Source a n l r xs ∧
      ∀ i∈xs, a.index (ptr a i)=f (ptr a i)+1 := by
  let a := setI x 58 (x.index 97)
  have same (i : Nat) (h : i≠58) : a.index i=x.index i := set_ne _ _ h
  have l' := same l (by omega)
  have r' := same r (by omega)
  have lo := b.low
  refine ⟨⟨fun _ h => same _ (by omega),fun _ _ => rfl,rfl,rfl⟩,
    ⟨b.positive,b.dim,b.base,b.arena,b.left,b.right,?_,?_,?_,?_,b.ordered,b.small⟩,?_⟩
  · change 100≤a.index l;rw [l'];exact lo
  · change a.index r≤a.index 97;rw [r'];exact b.high
  · change a.index l+xs.length=a.index r;rw [l',r'];exact b.length
  · change PeelArray.Block a.index (a.index l) xs
    rw [l']
    exact b.block.copy (fun _ _ _ => same _ (by omega))
  intro i h
  have := b.base
  exact (same (ptr x i) (by unfold ptr;omega)).trans (blocks i h)

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P}

theorem run (b : Source x n l r xs) (left : l<58) (right : r<58)
    (blocks : ∀ i∈xs, x.index (ptr x i)=f (ptr x i)+1) :
    ∃ y t, Runs sc u (program l r) x y (cost n xs.length) ∧
      Fixed (x.index 97) x y ∧ y.index 97=top (x.index 97) n ∧
      Image y n (x.index 97) (x.index 23) xs f t := by
  let a := after sc x note
  obtain ⟨keep,start,words⟩ := memo b left right blocks
  obtain ⟨z,ys,t,p,h⟩ := PortRecordScale.assembled (sc:=sc) (u:=u) (x:=a) start words
  obtain ⟨y,q,v,floor,img⟩ := freezeBank (sc:=sc) (u:=u) start rfl h
  exact ⟨y,t,(straight sc u x note).seq (p.seq q),keep.join v (Nat.le_refl _),floor,img⟩

theorem paid (T : Table) (b : Source x n l r xs) (left : l<58) (right : r<58)
    (blocks : ∀ i∈xs, x.index (ptr x i)=f (ptr x i)+1) :
    ∃ y t, Runs sc u (program l r) x y (3*physical n*packet T n) ∧
      Fixed (x.index 97) x y ∧ y.index 97=top (x.index 97) n ∧
      Image y n (x.index 97) (x.index 23) xs f t := by
  obtain ⟨y,t,p,h⟩ := run (sc:=sc) (u:=u) b left right blocks
  exact ⟨y,t,p.mono (pay T b.positive b.lengthOK),h⟩

#print axioms pay
#print axioms memo
#print axioms run
#print axioms paid

end PortRecordBank
