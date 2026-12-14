import PortLaneLayout

/-! Compact left-to-right ordinals for every complete-tree leaf,
including empty padding. The layout needs no separately supplied
logical route for an ordinal written by sequential initialization. -/
namespace PortLaneRoutes
open Lean.Grind PortDeadlineTree
open PortDeadlineHeap (leafLabel)
set_option linter.unusedSectionVars false

def ordinal : Route d → Nat
  | .here => 0
  | .left r => ordinal r
  | @Route.right d r => 2^d+ordinal r

theorem ord_bounded (r : Route d) : ordinal r<2^d := by
  induction r with
  | here => decide
  | left r h => simp only [ordinal,Nat.pow_succ];omega
  | right r h => simp only [ordinal,Nat.pow_succ];omega

theorem label (p : Nat) (r : Route d) : leafLabel p r=p*2^d+ordinal r := by
  induction r generalizing p with
  | here => simp [ordinal,leafLabel]
  | @left d r ih =>
    rw [ordinal,leafLabel,ih,Nat.pow_succ]
    congr 1
    ac_rfl
  | @right d r ih =>
    rw [ordinal,leafLabel,ih,Nat.pow_succ,Nat.add_mul,Nat.one_mul]
    have e : 2*p*2^d=p*(2^d*2) := by ac_rfl
    rw [e,Nat.add_assoc]

theorem record (Q : Nat) (r : Route d) : PortLaneLayout.record Q r=Q+6*ordinal r := by
  simp only [PortLaneLayout.record,label,Nat.one_mul,Nat.add_sub_cancel_left]

def routeAt : (d : Nat) → Nat → Route d
  | 0,_ => .here
  | d+1,n => if n<2^d then .left (routeAt d n) else .right (routeAt d (n-2^d))

theorem exactAt {d : Nat} {i : Nat} (h : i<2^d) : ordinal (routeAt d i)=i := by
  induction d generalizing i with
  | zero => simp [routeAt,ordinal]; omega
  | succ d ih =>
    simp only [Nat.pow_succ] at h
    by_cases yes : i<2^d
    · simp [routeAt,yes,ordinal,ih yes]
    · have right : i-2^d<2^d := by omega
      simp [routeAt,yes,ordinal,ih right]
      omega

theorem recover (r : Route d) : routeAt d (ordinal r)=r := by
  apply PortLaneLayout.label_injective 1
  rw [label,label,exactAt (ord_bounded r)]

theorem indexed (q : Nat) (i : Nat) (hi : i<2^d) :
    PortLaneLayout.record q (routeAt d i)=q+6*i := by
  rw [record,exactAt hi]

#print axioms indexed
end PortLaneRoutes
