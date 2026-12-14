import PortScrubMap

/-! The predecessor's tag, side and staging address are copied. For an
inactive or root entry, the unused indirect reads need no memory invariant. -/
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
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}

def fetchOwner : List Atom :=
  [.get 13 18,.get 14 13,.inc 13,.get 19 13,.inc 13,.get 20 13]
def fetchSide : List Atom :=
  [.mov 21 20,.inc 21,.mov 29 17,.inc 29,.inc 29,.mov 30 29,.inc 30,.get 23 30]
def fetchParent : List Atom := [.mov 24 19,.inc 24,.get 25 24]
def fetchTone : List Atom := [.mov 26 25,.inc 26,.inc 26,.inc 26,.get 27 26]
def confirm := equal 23 22 zero15 (equal 19 11 zero15
  (equal 14 21 (equal 23 27 zero15 (block [.mov 15 25])) zero15))

def see := ((block fetchOwner ;;ₚ block fetchSide) ;;ₚ block fetchParent) ;;ₚ block fetchTone
def examine := see ;;ₚ confirm

theorem ownerRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (lo : 64≤x.index (x.index 18)) :
    ∃ y,Runs sc u (block fetchOwner) x y 6 ∧ Untouched x y 13 20 ∧
      y.index 14=x.index (x.index (x.index 18)) ∧
      y.index 19=x.index (x.index (x.index 18)+1) ∧
      y.index 20=x.index (x.index (x.index 18)+2) ∧
      y.index 17=x.index 17 ∧ y.index 18=x.index 18 ∧ y.index 16=x.index 16 := by
  have key (i j : Nat) (l : i<64) : x.index (x.index 18)+j≠i := by omega
  have a : x.index (x.index 18)≠13 := by omega
  refine ⟨_,straight sc u x fetchOwner,⟨?_,rfl,rfl,rfl⟩,?_,?_,?_,rfl,rfl,rfl⟩
  · intro i o
    simp only [fetchOwner,after,act]
    repeat rw [set_ne _ _ (by omega)]
  · change (setI x 13 (x.index (x.index 18))).index (x.index (x.index 18))=_
    exact set_ne _ _ a
  · simp [fetchOwner,after,act,setI,ParityMachine.put,a,
      key 13 1 (by decide),key 14 1 (by decide)]
  simp [fetchOwner,after,act,setI,ParityMachine.put,a,
    key 13 1 (by decide),key 14 1 (by decide),
    key 13 2 (by decide),key 14 2 (by decide),key 19 2 (by decide)]

theorem sideRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (lo : 64≤x.index 17) :
    ∃ y,Runs sc u (block fetchSide) x y 8 ∧ Untouched x y 21 30 ∧
      y.index 21=x.index 20+1 ∧ y.index 29=x.index 17+2 ∧
      y.index 23=x.index (x.index 17+3) ∧ y.index 22=x.index 22 ∧
      y.index 28=x.index 28 := by
  have a : x.index 17+3≠21 := by omega
  have b : x.index 17+3≠29 := by omega
  have c : x.index 17+3≠30 := by omega
  refine ⟨_,straight sc u x fetchSide,⟨?_,rfl,rfl,rfl⟩,rfl,rfl,?_,rfl,rfl⟩
  · intro i o
    simp only [fetchSide,after,act]
    repeat rw [set_ne _ _ (by omega)]
  simp [fetchSide,after,act,setI,ParityMachine.put,a,b,c]

theorem predRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) :
    ∃ y,Runs sc u (block fetchParent) x y 3 ∧ Untouched x y 24 25 ∧
      (64≤x.index 19→y.index 25=x.index (x.index 19+1)) := by
  refine ⟨_,straight sc u x fetchParent,⟨?_,rfl,rfl,rfl⟩,?_⟩
  · intro i o
    simp only [fetchParent,after,act]
    repeat rw [set_ne _ _ (by omega)]
  intro lo
  have a : x.index 19+1≠24 := by omega
  simp [fetchParent,after,act,setI,ParityMachine.put,a]

theorem toneRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P) :
    ∃ y,Runs sc u (block fetchTone) x y 5 ∧ Untouched x y 26 27 ∧
      (64≤x.index 25→y.index 27=x.index (x.index 25+3)) := by
  refine ⟨_,straight sc u x fetchTone,⟨?_,rfl,rfl,rfl⟩,?_⟩
  · intro i o
    simp only [fetchTone,after,act]
    repeat rw [set_ne _ _ (by omega)]
  intro lo
  have a : x.index 25+3≠26 := by omega
  simp [fetchTone,after,act,setI,ParityMachine.put,a]

theorem confirmRun (sc : Scalars P) (u : Input F P) (x : Ctrl F P)
    (zero : x.index 11=0) (one : x.index 22=1) (next : x.index 21=x.index 20+1) :
    Runs sc u confirm x (setI x 15 (edge (x.index 23) (x.index 19) (x.index 14)
      (x.index 20) (x.index 25) (x.index 27))) 13 := by
  have off : Runs sc u zero15 x (setI x 15 0) 1 := straight sc u x _
  have on : Runs sc u (block [.mov 15 25]) x (setI x 15 (x.index 25)) 1 := straight sc u x _
  have h := branch15 23 22 off (branch15 19 11 off (branch15 14 21
    (branch15 23 27 off on) off))
  rw [zero,one,next] at h
  exact h

#print axioms ownerRun
#print axioms sideRun
#print axioms predRun
#print axioms toneRun
#print axioms confirmRun

end PortScrub
