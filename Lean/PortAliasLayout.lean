import PortAliasBase
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The entire low axis address space is dense. Real coordinates do not
move. Each live cut has an independently decodable key, and its oriented
row and column form one adjacent even/odd pair. -/
namespace PortChart.Exit.Compact
open Lean.Grind ParityCode ParityLayout ParityBud ForestLine.Executable
open PortController (fullLabels span)
open SinglePortStart
set_option linter.unusedSectionVars false
set_option maxHeartbeats 900000
variable {F P : Type} {n i j k : Nat} {g : ForestLine.Executable.Shelf F} {w : Books P}

def labels (n : Nat) (w : Books P) := List.range n ++ ends w.ds
def axis (n : Nat) (w : Books P) := Alias.compact 0 (labels n w)
def cut (w : Books P) := Alias.compact 0 w.cs
def capacity (n : Nat) (w : Books P) := n+2*w.cs.length

structure Indexed (n : Nat) (g : ForestLine.Executable.Shelf F) (w : Books P) : Prop where
  real : (List.range n).Perm (g.B++g.N)
  layout : g.Layout w.ds
  disjoint : g.axes.Nodup
  keys : w.cs.Nodup

theorem count (n : Nat) (w : Books P) : (labels n w).length=capacity n w := by
  simp only [labels,capacity,List.length_append,List.length_range,ends_len,Books.ds,List.length_map]

namespace Indexed
variable (h : Indexed n g w)
include h

theorem all : (labels n w).Perm g.axes := by
  have p : (g.D++g.E).Perm (ends w.ds) := by rw [h.layout.1,h.layout.2];exact split_dummy _
  exact (h.real.append p.symm).trans (grouping g.B g.N g.D g.E).symm

theorem nd : (labels n w).Nodup := h.all.nodup_iff.mpr h.disjoint

theorem realBlock :
    (List.range n).map (axis n w).put=List.range n ∧
    (ends w.ds).map (axis n w).put=List.range' n (2*w.cs.length) := by
  have a := Alias.first h.nd
  rw [count,capacity,labels,List.map_append,List.range_eq_range' (n:=n+2*w.cs.length),
    ←List.range'_append_1 (s:=0) (m:=n),Nat.zero_add,←List.range_eq_range'] at a
  exact ⟨List.append_inj_left a (by simp),List.append_inj_right a (by simp)⟩

theorem fixed (m : i<n) : (axis n w).put i=i := by
  have a : (List.range n).map (axis n w).put=(List.range n).map id := by
    rw [h.realBlock.1,List.map_id]
  exact List.map_inj_left.mp a _ (List.mem_range.mpr m)

theorem fixedBack (m : i<n) : (axis n w).get i=i :=
  (congrArg (axis n w).get (h.fixed m).symm).trans ((axis n w).decode i)

theorem axisSmall : (axis n w).put i < capacity n w ↔ i∈g.axes := by
  rw [←count,←h.all.mem_iff]
  exact Alias.short h.nd

theorem cutSmall : (cut w).put k<w.cs.length ↔ k∈w.cs := Alias.short h.keys

theorem recoverAxis (m : i<capacity n w) : (axis n w).get i∈g.axes := by
  rw [←h.axisSmall,(axis n w).encode];exact m

theorem recoverCut (m : k<w.cs.length) : (cut w).get k∈w.cs := by
  rw [←h.cutSmall,(cut w).encode];exact m

omit h in
theorem linkFormula {l : List Nat} {f : Nat→Nat×Nat} {a b : Alias} {base c : Nat}
    (eq : (ends (l.map f)).map a.put=List.range' base (2*l.length))
    (d : l.map b.put=List.range' c l.length)
    (m : k∈l) :
    a.put (f k).1+2*c=base+2*b.put k ∧
    a.put (f k).2+2*c=base+2*b.put k+1 := by
  induction l generalizing base c with
  | nil => simp at m
  | cons i l ih =>
    rw [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at d
    rw [List.map_cons,List.length_cons,Nat.mul_succ,List.range'_succ,List.range'_succ] at eq
    have z : (a.put (f i).1 :: a.put (f i).2 :: (ends (l.map f)).map a.put)
        = base :: (base+1) :: List.range' (base+1+1) (2*l.length) := eq
    rw [List.cons.injEq,List.cons.injEq] at z
    rcases List.mem_cons.mp m with rfl|mem
    · constructor <;> omega
    have res := ih z.2.2 d.2 mem
    constructor <;> omega

theorem links (m : k∈w.cs) :
    (axis n w).put (w.link k).1=n+2*(cut w).put k ∧
    (axis n w).put (w.link k).2=n+2*(cut w).put k+1 := by
  exact linkFormula (f:=w.link) h.realBlock.2 (Alias.ordered 0 h.keys) m

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {u : Input F P} {sc : Scalars P} {s : Frontline F P}

omit h in
theorem station (a : Station sc u s w) (even : u.m%2=0) :
    Indexed (span u) s.desk.shelf w := by
  refine ⟨?_,a.escrow.layout,a.armed.ready.live.sparse.1,a.escrow.unique⟩
  rw [←fullLabels u even]
  exact a.armed.ready.table.part

end Indexed

#print axioms Indexed.links
#print axioms Indexed.station
end PortChart.Exit.Compact
