import PortSignedCapScan

namespace PortSignedCap
open Lean.Grind ParityPrice ParityCode
open PortChart (Runs)
open ForestLine.Executable (Desk)
open PortChart.Exit (Books)
open PortDeadlineMerge (cell key)
open PortDeadlineTree (Entry)
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3700000
set_option maxRecDepth 6500

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] [OrderedAdd P]
  {sc : Scalars P} {u : Input F P} {x y : Ctrl F P} {w : Books P} {a : Desk F P}
  {mark : Nat→Option Nat} {slot : Nat→Nat}

def entry (ok : Nat→Bool) (q : Nat→Lex P) (r : Nat→Nat) (k : Nat) :
    Option (Entry (Lex P)) := if ok k then some (q k,r k) else none

theorem reduce_append (xs ys : List (Option (Entry (Lex P)))) (v : Option (Entry (Lex P))) :
    reduce (xs++ys) v=reduce ys (reduce xs v) := by
  induction xs generalizing v with
  | nil => rfl
  | cons a as ih => exact ih (PortDeadlineTree.choose a v)

theorem reversed (xs : List (Option (Entry (Lex P)))) :
    reduce xs.reverse none=xs.foldr PortDeadlineTree.choose none := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [List.reverse_cons,reduce_append,ih]
    rfl

theorem modeled (ok : Nat→Bool) (q : Nat→Lex P) (r : Nat→Nat) (ks : List Nat) :
    (ks.map (entry ok q r)).foldr PortDeadlineTree.choose none =
      (ParityEnumerate.best ok q ks).map fun k=>(q k,r k) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.map_cons,List.foldr_cons,ih,ParityEnumerate.best]
    unfold entry
    cases b : ok k <;> cases old : ParityEnumerate.best ok q ks <;>
      simp only [b,old,Bool.false_eq_true,ite_false,ite_true,Option.map_none,Option.map_some,PortDeadlineTree.choose]
    split <;> rfl

/-- Packed, immutable raw descriptors. Each one has the raw pointer
of that cut's signed price or zero if it is not currently falling.
Labels live in a separate index slot of the same price record. -/
structure Prepared (x : Ctrl F P) (w : Books P) (a : Desk F P) (mark : Nat→Option Nat)
    (slot : Nat→Nat) : Prop where
  source : 100≤x.index 83
  dest : 100≤x.index 85
  count : x.index 84=x.index 83+w.cs.length
  separate : x.index 85<x.index 83 ∨ x.index 84≤x.index 85
  empty : x.index (x.index 85)=0
  order : stream x (x.index 83) w.cs.length =
    (w.cs.reverse.map (entry (w.falling a mark) w.q slot))
  named : ∀ k∈w.cs,x.index (slot k+2)=k
  frame : ∀ k∈w.cs,100≤slot k ∧ slot k+2≠x.index 85

structure Selected (x y : Ctrl F P) (w : Books P) (a : Desk F P)
    (mark : Nat→Option Nat) (slot : Nat→Nat) : Prop where
  dst : y.index 85=x.index 85
  timed : (cell y (x.index 85)).map (fun e=>e.1+e.1)=w.cap a mark
  none : w.winner a mark=none → y.index (x.index 85)=0
  some : ∀ k,w.winner a mark=some k →
    y.index (x.index 85)=slot k ∧ y.index (slot k+2)=k ∧ key y (slot k)=w.q k
  fixed : ∀ i,i<75 ∨ 85<i→i≠x.index 85→y.index i=x.index i
  values : y.value=x.value
  field : y.field=x.field
  result : y.result=x.result

theorem exactCap (in' : Prepared x w a mark slot) :
    ∃ y,Runs sc u scan x y (24*w.cs.length+1) ∧ Selected x y w a mark slot := by
  obtain ⟨y,code,out⟩ := run (sc:=sc) (u:=u) in'.source in'.dest in'.count in'.separate
  have r : cell y (x.index 85)=(w.winner a mark).map (fun k=>(w.q k,slot k)) := by
    rw [out.result,in'.order,show cell x (x.index 85)=none from ite_eq_left in'.empty,
      List.map_reverse,reversed,modeled]
    rfl
  refine ⟨y,code,out.dst,?_,?_,?_,out.keep,out.val,out.field,out.res⟩
  · rw [r,Option.map_map]
    rfl
  · intro no
    rw [no] at r
    by_cases hz : y.index (x.index 85)=0
    · exact hz
    simp only [cell,ite_eq_right hz,Option.map_none,reduceCtorEq] at r
  intro k yes
  rw [yes] at r
  have win := ParityEnumerate.best_spec (w.falling a mark) w.q w.cs
  change w.winner a mark=some k at yes
  change ParityEnumerate.BestSpec (w.falling a mark) w.q w.cs (w.winner a mark) at win
  rw [yes] at win
  have hk := win.1
  have addr := in'.frame k hk
  by_cases hz : y.index (x.index 85)=0
  · simp only [cell,hz,ite_true,Option.map_some,reduceCtorEq] at r
  rw [cell,ite_eq_right hz,Option.map_some,Option.some.injEq,Prod.mk.injEq] at r
  refine ⟨r.2,(out.keep _ (.inr (by omega)) addr.2).trans (in'.named _ hk),?_⟩
  simpa only [r.2] using r.1

#print axioms exactCap
end PortSignedCap
