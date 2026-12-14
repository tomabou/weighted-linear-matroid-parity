import PortScrubPlan
import PortScrubSeed

/-! Each physical slot is temporarily point-addressed into the new DAG
sheet. Only the otherwise unused scratch word at an owner is changed. -/
namespace PortScrub
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Exit.Sweeper (Cue Plays stage deck card order lane Within)
open PortChart.Exit.Sweeper.Driver (words tag program price)
open TensorBlocks (Table)
open StencilPort (header)
open ForestLine.Executable (Desk Frontline)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z w v : Ctrl F P} {u : Input F P} {t : Table}
  {a b e : Cue} {cs ds es ls rs ps qs : List Cue} {D : Nat→Nat}
  {N T M B A n R i j k l p q : Nat} {f : Frontline F P}
open PortArm (owner slot pointer Directory)
open PortArm.Donor (Tagged)
open PortRoster (Roster Encoded Shows Slot)
open PortRoster.Stem (encode)
open PortChart.Exit (Station Books)
open PortScanArena (mark Arena)
open PortChart.Exit.Sweeper (scheduling stageEq deckSize axisCol)
open PortChart.Replay (hop jumped hopRun Untouched)
variable {r : Roster} {h₀ : Books P} {L : Nat}
def zero15 := block [.lit 15 0]
def one15 := block [.lit 15 1]
def paint15 := equal 14 22 (equal 13 11 one15 (equal 13 22 zero15
  (equal 13 23 zero15 (block [.lit 15 2])))) one15

def fetchPaint : List Atom := [.get 13 12,.get 14 21,.get 27 20,
  .mov 29 17,.inc 29,.mov 30 29,.inc 30,.inc 30]
def storePaint : List Atom := [.save 19 27,.save 18 17,.save 29 10,.save 30 15]
def growLeft : List Atom := [.inc 10,.inc 12,.inc 17,.inc 17,.inc 17,.inc 17,.inc 18]
def growRight : List Atom := [.inc 18,.inc 19,.inc 19,.inc 19,.inc 19,.inc 20,.inc 21]
def agePaint := block growLeft ;;ₚ block growRight
def ink := ((block fetchPaint ;;ₚ paint15) ;;ₚ block storePaint) ;;ₚ agePaint

structure Inked (x y : Ctrl F P) : Prop where
  a : y.index (x.index 19)=x.index (x.index 20)
  b : y.index (x.index 18)=x.index 17
  c : y.index (x.index 17+1)=x.index 10
  d : y.index (x.index 17+3)=color (x.index (x.index 12)) (x.index (x.index 21))
  step : y.index 10=x.index 10+1
  roster : y.index 12=x.index 12+1
  ptr : y.index 17=x.index 17+4
  dst : y.index 18=x.index 18+2
  owner : y.index 19=x.index 19+4
  tag : y.index 20=x.index 20+1
  role : y.index 21=x.index 21+1
  keep : ∀ i,i<10 ∨ i=11 ∨ i=16 ∨ i=22 ∨ i=23 ∨ i=28 ∨ 36<i →
    i≠x.index 19 → i≠x.index 18 → i≠x.index 17+1 → i≠x.index 17+3 → y.index i=x.index i
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}
variable {c d : Cmd}

theorem branch15 (i j : Nat) (left : Runs sc u c x (setI x 15 l) k)
    (right : Runs sc u d x (setI x 15 p) n) :
    Runs sc u (equal i j c d) x
      (setI x 15 (if x.index i=x.index j then l else p)) (max k n+3) := by
  by_cases e : x.index i=x.index j
  · rw [ite_eq_left e];exact (Runs.eq e left d).mono (by omega)
  rw [ite_eq_right e];exact (Runs.ne e right c).mono (by omega)

theorem paint15Run (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (zero : x.index 11=0) (one : x.index 22=1) (three : x.index 23=3) :
    Runs sc u paint15 x (setI x 15 (color (x.index 13) (x.index 14))) 13 := by
  have w (v : Nat) : Runs sc u (block [.lit 15 v]) x (setI x 15 v) 1 := straight sc u x _
  have h := branch15 14 22 (branch15 13 11 (w 1) (branch15 13 22 (w 0)
      (branch15 13 23 (w 0) (w 2)))) (w 1)
  rw [zero,one,three] at h
  exact h

theorem storePaintRun (sc : Scalars P) (x : Ctrl F P)
    (a : 64≤x.index 18) (b : x.index 18<x.index 19) (d : x.index 19<x.index 29)
    (e : x.index 29<x.index 30) :
    let y:=after sc x storePaint
    y.index (x.index 19)=x.index 27 ∧ y.index (x.index 18)=x.index 17 ∧
    y.index (x.index 29)=x.index 10 ∧ y.index (x.index 30)=x.index 15 ∧
    ∀ i,i≠x.index 19→i≠x.index 18→i≠x.index 29→i≠x.index 30→y.index i=x.index i := by
  simp only [storePaint,after,act]
  have l (i : Nat) (lo : i<64) : i≠x.index 19 ∧ i≠x.index 18 ∧ i≠x.index 29 := by omega
  simp only [set_ne _ _ (l 30 (by decide)).2.2,set_ne _ _ (l 30 (by decide)).2.1,
    set_ne _ _ (l 30 (by decide)).1,set_ne _ _ (l 15 (by decide)).2.2,
    set_ne _ _ (l 15 (by decide)).2.1,set_ne _ _ (l 15 (by decide)).1,
    set_ne _ _ (l 10 (by decide)).2.1,set_ne _ _ (l 10 (by decide)).1,
    set_ne _ _ (l 29 (by decide)).2.1,set_ne _ _ (l 29 (by decide)).1,
    set_ne _ _ (l 18 (by decide)).1,set_ne _ _ (l 17 (by decide)).1]
  refine ⟨?_,?_,?_,?_,?_⟩
  all_goals try intros
  all_goals repeat rw [set_ne _ _ (by omega)]
  all_goals exact set_eq _ _ _

structure Wet (x w : Ctrl F P) : Prop where
  j : w.index 27=x.index (x.index 20)
  c : w.index 15=color (x.index (x.index 12)) (x.index (x.index 21))
  q : w.index 29=x.index 17+1
  r : w.index 30=x.index 17+3
  keep : ∀ i,i<13 ∨ 15<i ∧ i<27 ∨ i=28 ∨ 30<i→w.index i=x.index i
  field : w.field=x.field
  val : w.value=x.value
  res : w.result=x.result

theorem wetRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (lt : 64≤x.index 20) (lu : 64≤x.index 21)
    (zero : x.index 11=0) (one : x.index 22=1) (three : x.index 23=3) :
    ∃ w,Runs sc u (block fetchPaint ;;ₚ paint15) x w 21 ∧ Wet x w := by
  let v := after sc x fetchPaint
  let w := setI v 15 (color (v.index 13) (v.index 14))
  have h : Runs sc u paint15 v w 13 := paint15Run sc u v zero one three
  refine ⟨w,(straight sc u x fetchPaint).seq h,?_,?_,rfl,rfl,?_,rfl,rfl,rfl⟩
  · have j : v.index 27=x.index (x.index 20) := by
      let a:=setI x 13 (x.index (x.index 12))
      change (setI a 14 (a.index (x.index 21))).index (x.index 20)=_
      rw [set_ne _ _ (by omega)]
      exact set_ne _ _ (by omega)
    exact j
  · have j : v.index 14=x.index (x.index 21) := by
      change (setI x 13 (x.index (x.index 12))).index (x.index 21)=_
      exact set_ne _ _ (by omega)
    change color (v.index 13) (v.index 14)=_
    rw [j];rfl
  intro i lo
  simp only [w,v,fetchPaint,after,act]
  repeat rw [set_ne _ _ (by omega)]

#print axioms branch15
#print axioms paint15Run
#print axioms storePaintRun
#print axioms wetRun

end PortScrub
