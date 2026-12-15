import PortChartBlock

/-! Inner in-place pivot operations. The protected pivot row is read until the whole sweep has finished, then cleared separately. Only the two explicitly designated fields may change per cell. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {x y z : Ctrl F P} {i j k l r c a b : Nat}


def readF (x : Ctrl F P) (k : Nat) := x.field (x.index k)

def cellValue (x : Ctrl F P) :=
  if x.index 68 = x.index 60 then readF x 69
  else if x.index 72 = x.index 61 then 0
  else if x.index 72 = x.index 60 then readF x 66
  else readF x 69 + readF x 66 * readF x 71

def mulAdd : Cmd := block [.prod 67 66 71,.add 69 69 67]
def copyFac : Cmd := block [.add 69 66 6]
def clearCol : Cmd := block [.sub 69 6 6]
def putCell : Cmd := equal 68 60 skip (equal 72 61 clearCol (equal 72 60 copyFac mulAdd))

structure Writes (x y : Ctrl F P) (k scratch : Nat) (v : F) : Prop where
  key : y.index=x.index
  values : y.value=x.value
  result : y.result=x.result
  data : ∀ r, r≠scratch → y.field r = if r=k then v else x.field r

section
omit [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem Writes.single (x : Ctrl F P) (k scratch : Nat) (v : F) :
    Writes x (setF x k v) k scratch v :=
  ⟨rfl,rfl,rfl,fun _ _ => rfl⟩

theorem Writes.hold (x : Ctrl F P) (k scratch : Nat) :
    Writes x x k scratch (x.field k) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro r _
  split <;> grind

theorem Writes.get {v : F} (w : Writes x y k i v) (ne : k ≠ i) : y.field k = v := by
  rw [w.data k ne,ite_eq_left rfl]

theorem Writes.away {v : F} (w : Writes x y k i v) (a : r≠i) (b : r≠k) :
    y.field r = x.field r := by rw [w.data _ a,ite_eq_right b]

theorem scratchThen (x : Ctrl F P) (k scratch : Nat) (v w : F) :
    Writes x (setF (setF x scratch w) k v) k scratch v := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro r hr
  simp only [setF,put,ite_eq_right hr]

end

theorem mulAddRun (sc : Scalars P) (u : Input F P) (away : x.index 69 ≠ x.index 67) :
    ∃ y, Runs sc u mulAdd x y 2 ∧ Writes x y (x.index 69) (x.index 67)
      (readF x 69 + readF x 66 * readF x 71) := by
  refine ⟨_,straight sc u x [.prod 67 66 71,.add 69 69 67],?_⟩
  have h := scratchThen x (x.index 69) (x.index 67) (readF x 69 + readF x 66 * readF x 71)
    (readF x 66 * readF x 71)
  have e : (setF x (x.index 67) (readF x 66 * readF x 71)).field (x.index 69) = readF x 69 :=
    ite_eq_right away
  have f : (setF x (x.index 67) (readF x 66 * readF x 71)).field (x.index 67) =
      readF x 66 * readF x 71 := ite_eq_left rfl
  change Writes x (setF (setF x (x.index 67) (readF x 66 * readF x 71)) (x.index 69)
    ((setF x (x.index 67) (readF x 66 * readF x 71)).field (x.index 69) +
     (setF x (x.index 67) (readF x 66 * readF x 71)).field (x.index 67))) _ _ _
  rw [e,f];exact h

theorem cellRun (sc : Scalars P) (u : Input F P) (away : x.index 69 ≠ x.index 67)
    (zero : readF x 6 = 0) :
    ∃ y, Runs sc u putCell x y 11 ∧ Writes x y (x.index 69) (x.index 67) (cellValue x) := by
  unfold putCell cellValue
  by_cases kr : x.index 68 = x.index 60
  · rw [ite_eq_left kr]
    exact ⟨x,(Runs.eq kr (Runs.skip sc u x) _).mono (by decide),Writes.hold _ _ _⟩
  rw [ite_eq_right kr]
  by_cases jc : x.index 72 = x.index 61
  · rw [ite_eq_left jc]
    refine ⟨_,(Runs.ne kr (Runs.eq jc (straight sc u x [.sub 69 6 6]) _) _).mono (by decide),?_⟩
    change Writes x (setF x (x.index 69) (readF x 6 - readF x 6)) _ _ _
    rw [show readF x 6-readF x 6=0 by grind]
    exact Writes.single _ _ _ _
  rw [ite_eq_right jc]
  by_cases jr : x.index 72 = x.index 60
  · rw [ite_eq_left jr]
    refine ⟨_,(Runs.ne kr (Runs.ne jc (Runs.eq jr (straight sc u x [.add 69 66 6]) _) _) _).mono
      (by decide),?_⟩
    change Writes x (setF x (x.index 69) (readF x 66 + readF x 6)) _ _ _
    rw [zero,AddCommMonoid.add_zero]
    exact Writes.single _ _ _ _
  rw [ite_eq_right jr]
  obtain ⟨z,r,h⟩ := mulAddRun sc u away
  exact ⟨_,Runs.ne kr (Runs.ne jc (Runs.ne jr r _) _) _,h⟩

def factorValue (x : Ctrl F P) :=
  if x.index 68=x.index 61 then readF x 65 else -(readF x 70 * readF x 65)

def putFactor := equal 68 61 (block [.add 66 65 6]) (block [.prod 67 70 65,.sub 66 6 67])

theorem factorRun (sc : Scalars P) (u : Input F P) (away : x.index 6 ≠ x.index 67)
    (zero : readF x 6 = 0) :
    ∃ y, Runs sc u putFactor x y 5 ∧ Writes x y (x.index 66) (x.index 67) (factorValue x) := by
  unfold putFactor factorValue
  by_cases e : x.index 68=x.index 61
  · rw [ite_eq_left e]
    refine ⟨_,(Runs.eq e (straight sc u x [.add 66 65 6]) _).mono (by decide),?_⟩
    change Writes x (setF x (x.index 66) (readF x 65 + readF x 6)) _ _ _
    rw [zero,AddCommMonoid.add_zero]
    exact Writes.single _ _ _ _
  rw [ite_eq_right e]
  refine ⟨_,Runs.ne e (straight sc u x [.prod 67 70 65,.sub 66 6 67]) _,?_⟩
  let z := setF x (x.index 67) (readF x 70 * readF x 65)
  have f : z.field (x.index 67) = readF x 70 * readF x 65 := ite_eq_left rfl
  have d : z.field (x.index 6) = readF x 6 := ite_eq_right away
  change Writes x (setF z (x.index 66) (z.field (x.index 6) - z.field (x.index 67))) _ _ _
  rw [f,d,zero,show 0-readF x 70 * readF x 65= -(readF x 70 * readF x 65) by grind]
  exact scratchThen _ _ _ _ _

end PortChart

