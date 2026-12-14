import PortRoleDecode

/-! Bounded comparisons for the cut decoder; unconditionally discard
the two new dummy words, independently of old hidden labels. -/
namespace PortRole
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Replay (Untouched hop jumped hopRun)
open TensorBlocks (Table)
open PortRoster (Roster Encoded Layout)
open PortClockShift (code)
open PortScanArena (Arena Protected)
open PortFreshBank (Space)
open StencilPort (header)
open ParityGuard (Role)
open ForestLine.Executable (Book Desk Frontline)
set_option maxHeartbeats 1500000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z w v : Ctrl F P} {u : Input F P} {t : Table}
  {N T n R i j k b l p q : Nat} {s : Book P} {a : Desk F P} {f : Frontline F P}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {c d : Cmd}

def out (v : Nat) := block [.lit 18 v]
def checkPort := equal 17 12 (out 1) (equal 15 11 (out 0) (equal 16 10 (out 1) (out 0)))
def checkOwner := equal 14 11 (block [.mov 18 17])
    (equal 28 11 checkPort (equal 10 25 (out 0) checkPort))
def checkPair := equal 10 22 (out 0) (equal 10 23 (out 0) checkOwner)

theorem branch18 (i j : Nat) (left : Runs sc u c x (setI x 18 l) k)
    (right : Runs sc u d x (setI x 18 p) n) :
    Runs sc u (equal i j c d) x
      (setI x 18 (if x.index i=x.index j then l else p)) (max k n+3) := by
  by_cases e : x.index i=x.index j
  · rw [ite_eq_left e]
    exact (Runs.eq e left d).mono (by omega)
  rw [ite_eq_right e]
  exact (Runs.ne e right c).mono (by omega)

theorem steerRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (zero : x.index 11=0) (one : x.index 12=1) :
    Runs sc u checkPair x (setI x 18 (recode (x.index 17) (x.index 14) (x.index 15)
      (x.index 16) (x.index 28) (x.index 25) (x.index 10) (x.index 22) (x.index 23))) 25 := by
  have w (v : Nat) : Runs sc u (out v) x (setI x 18 v) 1 := straight sc u x _
  have l : Runs sc u (block [.mov 18 17]) x (setI x 18 (x.index 17)) 1 := straight sc u x _
  have p := branch18 17 12 (w 1) (branch18 15 11 (w 0) (branch18 16 10 (w 1) (w 0)))
  have a := branch18 14 11 l (branch18 28 11 p (branch18 10 25 (w 0) p))
  have d := branch18 10 22 (w 0) (branch18 10 23 (w 0) a)
  rw [zero,one] at d
  exact d

def inspectPort : List Atom :=
  [.get 13 35,.get 14 13,.inc 13,.get 15 13,.inc 13,.get 16 13,.get 17 36]
def emitPort : List Atom := [.save 36 18,.inc 35,.inc 35,.inc 36,.inc 10]
def handle := (block inspectPort ;;ₚ checkPair) ;;ₚ block emitPort

def color (x : Ctrl F P) :=
  let o := x.index (x.index 35)
  recode (x.index (x.index 36)) (x.index o) (x.index (o+1)) (x.index (o+2))
    (x.index 28) (x.index 25) (x.index 10) (x.index 22) (x.index 23)

structure Touched (x y : Ctrl F P) : Prop where
  atDest : y.index (x.index 36)=color x
  dst : y.index 36=x.index 36+1
  src : y.index 35=x.index 35+2
  step : y.index 10=x.index 10+1
  keep : ∀ i, i≠10 → i<13 ∨ 18<i → i≠35 → i≠36 → i≠x.index 36 → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

theorem handleRun (sc : Scalars P) (u : Input F P)
    (owner : 128≤x.index (x.index 35)) (dest : 128≤x.index 36)
    (zero : x.index 11=0) (one : x.index 12=1) :
    ∃ y, Runs sc u handle x y 37 ∧ Touched x y := by
  let w := after sc x inspectPort
  let v := setI w 18 (color x)
  have vRun : Runs sc u checkPair w v 25 := by
    have h := steerRun sc u w zero one
    have e : recode (w.index 17) (w.index 14) (w.index 15) (w.index 16)
        (w.index 28) (w.index 25) (w.index 10) (w.index 22) (w.index 23)=color x := by
      have ne (k : Nat) (l : k<100) : x.index 36≠k := by omega
      have no (k : Nat) (l : k<100) (i : Nat) : x.index (x.index 35)+i≠k := by omega
      have ofst : x.index (x.index 35)≠13 := by omega
      simp [w,color,inspectPort,after,act,setI,ParityMachine.put,ofst,
        no 13 (by decide) 1,no 13 (by decide) 2,no 14 (by decide) 1,
        no 14 (by decide) 2,no 15 (by decide) 2,ne 13 (by decide),ne 14 (by decide),
        ne 15 (by decide),ne 16 (by decide)]
    rw [e] at h
    exact h
  refine ⟨after sc v emitPort,((straight sc u x inspectPort).seq vRun).seq
    (straight sc u v emitPort),?_,?_,?_,?_,?_,rfl,rfl,rfl⟩
  · change (after sc v emitPort).index (v.index 36) = v.index 18
    have d : 128≤v.index 36 := dest
    simp only [emitPort,after,act]
    repeat rw [set_ne _ _ (by omega)]
    exact set_eq _ _ _
  · change (setI v (v.index 36) (v.index 18)).index 36+1 = v.index 36+1
    have d : 128≤v.index 36 := dest
    rw [set_ne _ _ (by omega)]
  · change (setI v (v.index 36) (v.index 18)).index 35+1+1 = v.index 35+2
    have d : 128≤v.index 36 := dest
    rw [set_ne _ _ (by omega)]
  · change (setI v (v.index 36) (v.index 18)).index 10+1 = v.index 10+1
    have d : 128≤v.index 36 := dest
    rw [set_ne _ _ (by omega)]
  intro i off gap l r away
  have vd : v.index 36=x.index 36 := rfl
  simp only [emitPort,after,act]
  repeat rw [set_ne _ _ (by omega)]
  change w.index i = x.index i
  simp only [w,inspectPort,after,act]
  repeat rw [set_ne _ _ (by omega)]

#print axioms branch18
#print axioms steerRun
#print axioms handleRun

end PortRole
