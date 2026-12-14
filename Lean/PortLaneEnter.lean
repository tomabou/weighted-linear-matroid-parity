import PortLaneSelect
import PortIndexLoop

/-! The repeated scan never supplies the current cursor or forbidden
block externally. Both are loaded from the previously selected lane,
and the actual row's one-based endpoint tag determines the block. -/
namespace PortLaneEnter
open Lean.Grind PortChart ParityCode ParityMachine
open PortIndexPhysical (Resident)
open PortIndexLoop (Entered)
set_option maxHeartbeats 2300000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

def boot (lane : Nat) : List Atom :=
  [.lit 94 lane,.get 94 94,.inc 94,.inc 94,.get 50 94,.get 64 50,
   .inc 94,.inc 94,.get 91 94,.mov 93 87,.lit 65 0,.lit 84 1,.lit 83 0,.lit 86 0]

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

structure Loaded (x y : Ctrl F P) (lane : Nat) : Prop where
  tag : y.index 64=x.index (x.index (x.index lane+2))
  cursor : y.index 91=x.index (x.index lane+4)
  stack : y.index 93=x.index 87
  floor : y.index 87=x.index 87
  alloc : y.index 60=x.index 60
  zero : y.index 65=0
  one : y.index 84=1
  noAnswer : y.index 83=0
  noTail : y.index 86=0
  keep : ∀ i≥100, y.index i=x.index i
  value : y.value=x.value
  field : y.field=x.field
  result : y.result=x.result

theorem loaded {lane : Nat} (slot : 100≤lane) (record : 100≤x.index lane)
    (source : 100≤x.index (x.index lane+2)) :
    Loaded x (after sc x (boot lane)) lane := by
  have ne (i j : Nat) (il : i≥100) (h : j<100) : i≠j := by omega
  have no (a i : Nat) (h : i<100) : x.index lane+a≠i := by omega
  have sh2 : x.index lane+1+1=x.index lane+2 := by omega
  have sh4 : x.index lane+2+1+1=x.index lane+4 := by omega
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl,rfl,rfl⟩
  all_goals try intro i h
  all_goals simp [boot,after,act,setI,put,sh2,sh4,ne lane 94 slot (by decide),
    ne _ 50 source (by decide),ne _ 94 source (by decide),
    no 2 94 (by decide),no 4 94 (by decide),no 4 50 (by decide),no 4 64 (by decide)]
  all_goals
    have disjoint (j : Nat) (lo : j<100) : i≠j := by omega
    simp [disjoint 94 (by decide),disjoint 50 (by decide),disjoint 64 (by decide),
      disjoint 91 (by decide),disjoint 93 (by decide),disjoint 65 (by decide),
      disjoint 84 (by decide),disjoint 83 (by decide),disjoint 86 (by decide)]

theorem run {lane start k : Nat} {f : Nat → Nat} {t : FiveScanIndex.Tree Nat Nat}
    (slot : 100≤lane) (record : 100≤x.index lane) (source : 100≤x.index (x.index lane+2))
    (tag : x.index (x.index (x.index lane+2))=k+1)
    (cursor : Resident start f x.index t (x.index (x.index lane+4)))
    (above : 100≤start) (alloc : x.index 60=start) (room : start≤x.index 87) :
    ∃ y, Runs sc u (block (boot lane)) x y 14 ∧ Loaded x y lane ∧
      Entered start k f t [] y ∧ y.index 60=start ∧ y.index 93=y.index 87 := by
  let y := after sc x (boot lane)
  have l : Loaded x y lane := loaded slot record source
  refine ⟨y,straight _ _ _ _,l,⟨above,?_,?_,l.tag.trans tag,l.zero,l.one,l.noAnswer,l.noTail⟩,
    l.alloc.trans alloc,l.stack.trans l.floor.symm⟩
  · rw [l.cursor]
    exact cursor.transport (fun i hi _ => l.keep i hi)
  · exact .nil (by rwa [l.stack])

theorem keepLow (lane i : Nat) (low : i<50) :
    (after sc x (boot lane)).index i=x.index i := by
  have ne (j : Nat) (hj : 50≤j) : i≠j := by omega
  simp only [boot,after,act,setI,put,ne 94 (by decide),ne 50 (by decide),ne 64 (by decide),
    ne 91 (by decide),ne 93 (by decide),ne 65 (by decide),ne 84 (by decide),
    ne 83 (by decide),ne 86 (by decide),ite_false]

#print axioms keepLow
#print axioms run
end PortLaneEnter
