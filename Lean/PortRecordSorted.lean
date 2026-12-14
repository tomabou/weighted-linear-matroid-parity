import PortRecordPerm

/-! Physical sorting of one compact endpoint class including metadata,
leaf filtering and all winner maintenance. Output is an actual contiguous
array of the original endpoint pointers, not a list of copied keys. -/
namespace PortRecordArena
open Lean.Grind ParityCode ParityMachine PortDeadlineTree
open PortChart hiding key
open PortDeadlineSort (TapeStream)
open PortDeadlineMerge (key)
open ParityPrice (Lex)
open PeelArray (Block)

def sortCmd := setup ;;ₚ PortDeadlineSort.program

theorem arrayOfGet {a : Nat → Nat} {p : Nat} {xs : List Nat}
    (m : ∀ i (h : i<xs.length), a (p+i)=xs[i]) : Block a p xs := by
  induction xs generalizing p with
  | nil => exact trivial
  | cons i xs ih =>
    refine ⟨m 0 (by simp),ih ?_⟩
    intro j hj
    rw [Nat.add_assoc,Nat.add_comm 1 j]
    exact m (j+1) (by simpa)

#print axioms arrayOfGet

namespace Zone

def fee (g : Zone) (n : Nat) := g.setupFee+((28*g.depth+17)*n+3)

variable {F P : Type} {g : Zone} {x y z : Ctrl F P} {i : Nat} {xs ys : List Nat}

theorem blockOfStream {vs : List (Entry (Lex P))} (m : TapeStream x y vs) :
    Block y.index (x.index 85) (vs.map (tag x)) := by
  apply arrayOfGet
  intro j l
  rw [List.getElem_map]
  exact m.2 j (by simpa using! l)

structure Saved (g : Zone) (x y : Ctrl F P) : Prop where
  low : ∀ i, i<60 → y.index i=x.index i
  mem : ∀ i, 100≤i → i<g.R ∨ g.endKey≤i ∧ i<x.index 85 → y.index i=x.index i
  prices : ∀ i, i<g.Q ∨ g.endKey≤i → y.value i=x.value i
  field : y.field=x.field
  result : y.result=x.result

theorem Saved.record (s : g.Saved x y) (sep : g.Separated) (hi : i<g.size) :
    y.index (g.ptr i)=x.index (g.ptr i) ∧ y.index (g.ptr i+1)=x.index (g.ptr i+1) ∧
      key y (g.ptr i)=key x (g.ptr i) := by
  obtain ⟨lo,hi⟩ := sep.ptrBounds hi
  obtain ⟨_,_,_,_⟩ := sep.levels
  refine ⟨s.mem _ lo (by omega),s.mem _ (by omega) (by omega),?_⟩
  unfold key
  rw [s.prices _ (by omega),s.prices _ (by omega)]

variable [LE P] [DecidableLE P]

omit [LE P] [DecidableLE P] in
theorem Safe.afterSort (m : g.Safe x y) (b : g.Begin x xs)
    (loReg : ∀ i<70, z.index i=y.index i)
    (keep : ∀ i, 100≤i → i∉g.heap.cells → i<y.index 85 → z.index i=y.index i)
    (val : z.value=y.value) (f : z.field=y.field) (r : z.result=y.result) : g.Saved x z := by
  obtain ⟨_,_,_,_⟩ := b.sep.levels
  have out := b.out
  have eq := m.output
  refine ⟨fun i h => (loReg _ (by omega)).trans (m.low i h),?_,fun i h => (congrFun val i).trans (m.prices i h), f.trans m.field, r.trans m.result⟩
  intro j lo e
  refine (keep _ lo ?_ (by omega)).trans (m.mem _ lo (by omega))
  intro h
  obtain ⟨_,_,_,_⟩ := b.sep.bounds _ h
  omega

structure Sorted (g : Zone) (x y : Ctrl F P) (xs ys : List Nat) : Prop extends g.Saved x y where
  finish : y.index 85=x.index 85+xs.length
  array : Block y.index (x.index 85) ys
  perm : ys.Perm (xs.map g.ptr)
  ordered : ys.Pairwise (fun a b => key y a≤key y b)

omit [DecidableLE P] in
theorem Sorted.original (s : g.Sorted x y xs ys) (b : g.Begin x xs) :
    ys.Pairwise (fun a c => key x a≤key x c) := by
  have eq (a) (m : a∈ys) : key y a=key x a := by
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp (s.perm.mem_iff.mp m)
    exact (s.toSaved.record b.sep (b.small _ h)).2.2
  exact s.ordered.imp_of_mem (by intro a c ha hc e;rw [←eq a ha,←eq c hc];exact e)

variable [Field F] [DecidableEq F] [IntModule P] [Std.IsLinearOrder P]
  {sc : Scalars P} {u : Input F P}

theorem sort (b : g.Begin x xs) :
    ∃ z ys, Runs sc u sortCmd x z (g.fee xs.length) ∧ g.Sorted x z xs ys := by
  obtain ⟨y,r,s,p,m⟩ := make (sc:=sc) (u:=u) b
  obtain ⟨z,vs,t,h,order,count,a,loReg,pres,val,f,rst⟩ :=
    PortDeadlineSort.sortCompleteFrame (sc:=sc) (u:=u) m
  have e := p.permutation b.ordered b.small h
  have len := e.length_eq
  rw [List.length_map,List.length_map] at len
  rw [←count,len] at t
  refine ⟨z,vs.map (tag y),r.seq t,s.afterSort b loReg pres val f rst,?_,?_,e,?_⟩
  · rw [a.1,s.output,len]
  · rw [←s.output]; exact blockOfStream a
  simpa only [key,val] using! p.inOrder h order

#print axioms blockOfStream
#print axioms Saved.record
#print axioms Safe.afterSort
#print axioms Sorted.original
#print axioms sort

end Zone
end PortRecordArena
