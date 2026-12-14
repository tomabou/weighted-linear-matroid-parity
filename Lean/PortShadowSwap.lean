import PortRefreshEpoch
import PortSignInstallRun
/-! Swap each owner's scratch word and its explicit mark in linear time;
the inverse pass will be the identical RAM command. -/
namespace PortShadow
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical key
open PortBill (physical)
open StencilPort (header)
open TensorBlocks (Table)
open ForestLine.Executable (Desk Frontline Book)
open PortArm (owner slot Directory)
open PortArm.Donor (Tagged)
open PortRoster.Stem (encode)
open PortChart.Exit (Books velocity)
open PortScanArena (mark Arena)
open PortChart.Replay (Untouched hop hopRun jumped)
open PortScrub (Start atStep atRun roles tags)
open PortClockShift (code)
open PortDeadlineMerge (key)
open PortLaunch.Records (ptr)
open ParityGuard (Role)
open ParityPrice (Lex)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4500
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {f : Frontline F P} {w : Books P} {s : Book P} {δ : Lex P}
  {a : Desk F P} {tag : Nat→Option Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P}

def shadow (T N : Nat) := T+26*N
def base (n R : Nat) := R+282*physical n
def donor (T N i : Nat) := tags T N+i

def exchange : List Atom := [.get 26 24,.get 27 25,.save 24 27,.save 25 26]
def stride : List Atom := [.inc 24,.inc 24,.inc 24,.inc 24,.inc 25,.inc 29]
def each := block exchange ;;ₚ block stride
def first : List Atom := [.mov 24 19,.mov 25 20,.lit 29 0]
def swap := block first ;;ₚ loop (.le 1 29) each

structure Changed (x y : Ctrl F P) (A B : Nat) : Prop where
  remain : ∀j,j<24 ∨ j=28 ∨ 29<j → j≠A → j≠B → y.index j=x.index j
  field : y.field=x.field
  val : y.value=x.value
  res : y.result=x.result
  a : y.index A=x.index B
  b : y.index B=x.index A
  left : y.index 24=A+4
  right : y.index 25=B+1
  count : y.index 29=x.index 29+1

theorem eachRun (sc : Scalars P) (u : Input F P) (a : x.index 24=A)
    (b : x.index 25=B) (l : 49≤A) (n : A<B) :
    ∃y,Runs sc u each x y 10 ∧ Changed x y A B := by
  let v := after sc x exchange
  let y := after sc v stride
  have k (j : Nat) (m : j≠26) (h : j≠27) (a' : j≠A) (b' : j≠B) :
      v.index j=x.index j := by
    simp [v,exchange,after,act,setI,put,a,b,m,h,a',b',show 25≠A by omega]
  have l₀ : v.index A=x.index B := by
    simp [v,exchange,after,act,setI,put,a,b,show 25≠A by omega,show A≠B by omega,
      show B≠26 by omega]
  have r₀ : v.index B=x.index A := by
    simp [v,exchange,after,act,setI,put,a,b,show 25≠A by omega,show 26≠A by omega]
  have c (j : Nat) (h : j≠24) (g : j≠25) (m : j≠29) : y.index j=v.index j := by
    simp [y,stride,after,act,setI,put,h,g,m]
  refine ⟨y,(straight sc u x exchange).seq (straight sc u v stride),
    fun j h m n=>(c j (by omega) (by omega) (by omega)).trans (k j (by omega) (by omega) m n),
    rfl,rfl,rfl,(c A (by omega) (by omega) (by omega)).trans l₀,
    (c B (by omega) (by omega) (by omega)).trans r₀,?_,?_,?_⟩
  · exact congrArg (·+4) ((k 24 (by decide) (by decide) (by omega) (by omega)).trans a)
  · exact congrArg (·+1) ((k 25 (by decide) (by decide) (by omega) (by omega)).trans b)
  exact congrArg (·+1) (k 29 (by decide) (by decide) (by omega) (by omega))

#print axioms eachRun

end PortShadow
