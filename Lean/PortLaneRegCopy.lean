import PortLanePrefixSeal

/-! A fixed block copies two disjoint index register intervals. This
lets a search prelude use the old address-resolution code without
changing any protected launch argument. -/
namespace PortLaneRegCopy
open Lean.Grind PortChart ParityCode ParityMachine
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

def copy (src dst : Nat) : Nat → List Atom
  | 0 => []
  | n+1 => .mov dst src :: copy (src+1) (dst+1) n

theorem length (src dst n : Nat) : (copy src dst n).length=n := by
  induction n generalizing src dst <;> simp [copy, *]

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P}

theorem writes (src dst n : Nat) (x : Ctrl F P)
    (sep : src+n≤dst ∨ dst+n≤src) (i : Nat) :
    (after sc x (copy src dst n)).index i =
      if dst≤i ∧ i<dst+n then x.index (src+(i-dst)) else x.index i := by
  induction n generalizing src dst x with
  | zero =>
    have none : ¬(dst≤i ∧ i<dst+0) := by omega
    rw [copy,after,ite_eq_right none]
  | succ n ih =>
    have still : (src+1)+n≤dst+1 ∨ (dst+1)+n≤src+1 := by omega
    rw [copy,after,ih _ _ _ still]
    by_cases point : i=dst
    · subst i
      have no : ¬(dst+1≤dst ∧ dst<dst+1+n) := by omega
      have ok : dst≤dst ∧ dst<dst+(n+1) := by omega
      simp [no,ok,act,setI,put]
    · have same : (dst+1≤i ∧ i<dst+1+n) ↔ (dst≤i ∧ i<dst+(n+1)) := by omega
      simp only [same]
      split
      next h =>
        have a : src+1+(i-(dst+1))=src+(i-dst) := by omega
        have outside : src+(i-dst)≠dst := by omega
        simp [a,act,setI,put,outside]
      next h => simp [act,setI,put,point]

theorem scalar (src dst n : Nat) (x : Ctrl F P) :
    let y := after sc x (copy src dst n)
    y.field=x.field ∧ y.value=x.value ∧ y.result=x.result := by
  induction n generalizing src dst x with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih => exact ih (src+1) (dst+1) (setI x dst (x.index src))

theorem run (src dst n : Nat) (x : Ctrl F P)
    (sep : src+n≤dst ∨ dst+n≤src) :
    ∃ y, Runs sc u (block (copy src dst n)) x y n ∧
      (∀ i ∈ List.range n, y.index (dst+i)=x.index (src+i)) ∧
      (∀ i, i<dst ∨ dst+n≤i → y.index i=x.index i) ∧
      y.field=x.field ∧ y.value=x.value ∧ y.result=x.result := by
  let y := after sc x (copy src dst n)
  have e := straight sc u x (copy src dst n)
  rw [length] at e
  refine ⟨y,e,?_,?_,scalar src dst n x⟩
  · intro i hi
    have range := List.mem_range.mp hi
    simpa [show dst≤dst+i ∧ dst+i<dst+n by omega,show dst+i-dst=i by omega] using
      writes (sc:=sc) src dst n x sep (dst+i)
  · intro i hi
    simpa [show ¬(dst≤i ∧ i<dst+n) by omega] using writes (sc:=sc) src dst n x sep i

#print axioms run
end PortLaneRegCopy
