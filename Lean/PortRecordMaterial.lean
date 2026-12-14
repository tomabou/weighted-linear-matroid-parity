import PortRecordPlace
import PortIndexMaterialize

/-! Bind the concrete sorted tape to the physical bottom-up builder.
Its entire checkpoint, including real endpoint prices and all lower
caller words, is protected throughout the construction. -/
namespace PortRecordScale
open Lean.Grind ParityCode ParityMachine PortChart
open PortIndexPhysical (Resident)
open FiveScanIndex (Tree Good items depth)
open PeelArray (Block)

def seats (x : Ctrl F P) (n k : Nat) := output x n+k
def rootCell (x : Ctrl F P) (n k : Nat) := output x n+5*k

structure Built (y z : Ctrl F P) (f : Nat → Nat) (ys : List Nat) (t : Tree Nat Nat) : Prop where
  keep : ∀ i, i<59 ∨ 100≤i ∧ i<y.index 85 → z.index i=y.index i
  vals : z.value=y.value
  field : z.field=y.field
  result : z.result=y.result
  cell : z.index 60=y.index 85+4*ys.length
  live : Resident (y.index 85+4*ys.length) f z.index t (z.index (z.index 60))
  good : Good f t
  nodes : items t=ys
  height : FiveScanIndex.depth t≤ys.length.log2+1

def build (l r : Nat) := PortRecordPlace.program l r ;;ₚ PortIndexMaterialize.program

variable {F P : Type} {x y z : Ctrl F P} {n k l r : Nat} {xs ys : List Nat} {f : Nat → Nat}

theorem readBlock {a : Nat → Nat} {s : Nat} (h : Block a s xs)
    (i : Nat) (hi : i<xs.length) : a (s+i)=xs[i] := by
  induction xs generalizing s i with
  | nil => simp at hi
  | cons j js ih =>
    change a s=j ∧ Block a (s+1) js at h
    cases i with
    | zero => exact h.1
    | succ i =>
      rw [show s+i.succ=s+1+i by omega]
      exact ih h.2 i (by simpa using! hi)

variable [LE P]

theorem Done.present (s : Done x y n xs ys) (b : Source x n l r xs)
    (blocks : ∀ i∈xs, x.index (ptr x i)=f (ptr x i)+1) (j : Nat) (h : j∈ys) :
    100≤j ∧ j<y.index 85 ∧ y.index j=f j+1 := by
  obtain ⟨i,m,rfl⟩ := List.mem_map.mp (s.perm.mem_iff.mp h)
  obtain ⟨lo,up,kept,_⟩ := s.endpoint b m
  obtain ⟨a,c,_⟩ := s.room b
  exact ⟨lo,by omega,kept.trans (blocks _ m)⟩

variable [Field F] [DecidableEq F] [IntModule P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P}

theorem Done.material (s : Done x y n xs ys) (b : Source x n l r xs)
    (blocks : ∀ i∈xs, x.index (ptr x i)=f (ptr x i)+1) :
    ∃ z t, Runs sc u (build l r) y z (183*xs.length+17) ∧ Built y z f ys t := by
  have bound : y.index l+ys.length=y.index r := by
    rw [s.keep l (.inl b.left),s.keep r (.inl b.right),s.total]; exact b.length
  obtain ⟨a,p,c,bk⟩ := PortRecordPlace.run (sc:=sc) (u:=u)
    (show r<60 from Nat.lt_trans b.right (by decide)) bound
  have lo : 100≤output x n := by
    obtain ⟨v,_,_⟩ := s.room b
    have := b.arena
    have := b.base
    omega
  have ll := s.finish
  have card := s.total
  have addr : a.index 80=output x n := by rw [c.first];omega
  have end' := c.last
  have high : 100≤y.index 85 := by omega
  have actual (i) (h : i<ys.length) : a.index (a.index 80+i)=ys[i] := by
    rw [addr,c.ix _ (by omega)]
    exact readBlock s.block i h
  have stamped (i) (m : i∈ys) : 100≤i ∧ i<y.index 85 ∧ a.index i=f i+1 := by
    obtain ⟨lo,up,eq⟩ := s.present b blocks i m
    exact ⟨lo,up,(c.ix i (.inr lo)).trans eq⟩
  obtain ⟨z,t,q,eq,pic,h,ls,d,w,v,e,rst⟩ := PortIndexMaterialize.runComplete
    (sc:=sc) (u:=u) (base:=y.index 85+4*ys.length) f ys high
    (by rw [addr];exact lo) (Nat.le_refl _) (by omega) (by omega) c.base bk c.size c.ptr
    c.z c.zz actual stamped
  refine ⟨z,t,(p.seq q).mono (by omega),?_,v.trans c.val,e.trans c.field,rst.trans c.res,
    eq,?_,h,ls,d⟩
  · intro i hi
    exact (w i (by omega)).trans (c.ix i (by omega))
  rw [eq]
  exact pic

#print axioms readBlock
#print axioms Done.present
#print axioms Done.material

end PortRecordScale
