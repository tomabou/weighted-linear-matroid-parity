import PortRoleAddress

/-! Locate the two physical words of the activated ordinary line.
No bit or integer-division instruction is used. The loop increments
an odd counter until it encounters the target pair. -/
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

def arm : List Atom := [.lit 15 1,.mov 37 36,.inc 37,.lit 11 0,.lit 12 1]
def addTwo : List Atom := [.inc 15,.inc 15,.inc 36,.inc 36,.inc 37,.inc 37]
def seek := block arm ;;ₚ loop (.le 107 15) (block addTwo)

structure AtPair (x y : Ctrl F P) (b j k : Nat) : Prop where
  point : y.index 107=j
  left : y.index 36=b+2*k
  right : y.index 37=b+2*k+1
  odd : y.index 15=2*k+1
  zero : y.index 11=0
  one : y.index 12=1
  keep : ∀ i,i<10 ∨ 37<i → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

theorem armed (sc : Scalars P) (m : x.index 36=b) (v : x.index 107=j) :
    AtPair x (after sc x arm) b j 0 := by
  refine ⟨v,m,?_,rfl,rfl,rfl,?_,rfl,rfl,rfl⟩
  · exact congrArg Nat.succ m
  intro i lo
  simp only [after,arm,act]
  repeat rw [set_ne _ _ (by omega)]

theorem seekMore (sc : Scalars P) (u : Input F P) (h : AtPair x y b j k)
    (l : k<j/2) :
    ¬test y (.le 107 15) ∧
      ∃ z, Runs sc u (block addTwo) y z 6 ∧ AtPair x z b j (k+1) := by
  refine ⟨by rw [test,h.point,h.odd];omega,after sc y addTwo,straight sc u y _,h.point,
    ?_,?_,?_,h.zero,h.one,?_,h.val,h.field,h.res⟩
  · change y.index 36+1+1=b+2*(k+1)
    rw [h.left];omega
  · change y.index 37+1+1=b+2*(k+1)+1
    rw [h.right];omega
  · change y.index 15+1+1=2*(k+1)+1
    rw [h.odd];omega
  intro i lo
  simp only [after,addTwo,act]
  repeat rw [set_ne _ _ (by omega)]
  exact h.keep i lo

theorem seekRun (sc : Scalars P) (u : Input F P) (m : x.index 36=b) (v : x.index 107=j) :
    ∃ y,Runs sc u seek x y (8*(j/2)+6) ∧ AtPair x y b j (j/2) := by
  obtain ⟨y,r,h⟩ := iterate (sc:=sc) (u:=u) (n:=j/2) (d:=.le 107 15)
    (body:=block addTwo) (k:=6) (fun i y=>AtPair x y b j i) (armed sc m v)
    (fun _ l _ s => seekMore sc u s l)
    (fun _ s => by rw [test,s.point,s.odd];omega)
  exact ⟨y,((straight sc u x arm).seq r).mono (by change 5+_≤_;omega),h⟩

#print axioms armed
#print axioms seekMore
#print axioms seekRun

end PortRole
