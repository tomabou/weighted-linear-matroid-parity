import PortShadowTick
import PortSignQuarter
/-! Reflect precisely the row coordinates of the dual vector, using
the maintained roster rather than a stale compacted label sequence. -/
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
open PortSignInstall (moveSign moveSignRun ValueAt)
open PortGauge.Deck (value)

def onRow (b : Nat) (v : Lex P) := if b=1 ∨ b=3 then -v else v
def chooseSign := equal 10 15 moveSign (equal 10 16 moveSign (block []))
def readSign : List Atom := [.get 10 14,.inc 14,.inc 11]
def nextSign : List Atom := [.inc 12,.inc 12,.inc 13,.inc 13]
def reflectOne := block readSign ;;ₚ chooseSign ;;ₚ block nextSign

theorem chooseSignRun (sc : Scalars P) (u : Input F P)
    (a : x.index 12=p) (b : x.index 13=p+1) (one : x.index 15=1) (three : x.index 16=3) :
    ∃y,Runs sc u chooseSign x y 12 ∧ ValueAt x y p (onRow (x.index 10) (value x p)) := by
  obtain ⟨z,k,h⟩ := moveSignRun sc u a b
  by_cases e : x.index 10=x.index 15
  · refine ⟨z,(Runs.eq e k _).mono (by decide),?_⟩
    rwa [onRow,ite_eq_left (Or.inl (e.trans one))]
  by_cases g : x.index 10=x.index 16
  · refine ⟨z,(Runs.ne e (Runs.eq g k _) _).mono (by decide),?_⟩
    rwa [onRow,ite_eq_left (Or.inr (g.trans three))]
  have skip : Runs sc u (block []) x x 0 := straight sc u x []
  exact ⟨x,(Runs.ne e (Runs.ne g skip _) _).mono (by decide),
    rfl,fun _ _=>rfl,rfl,rfl,(ite_eq_right (by omega)).symm⟩

structure RowStep (x y : Ctrl F P) (A p i : Nat) : Prop where
  same : ∀j,j<10 ∨ 14<j → y.index j=x.index j
  val : ∀j,j<p ∨ p+2≤j → y.value j=x.value j
  field : y.field=x.field
  res : y.result=x.result
  left : y.index 12=p+2
  right : y.index 13=p+2+1
  src : y.index 14=A+1
  count : y.index 11=i+1
  read : key y p=onRow (x.index A) (key x p)

theorem reflectOneRun (sc : Scalars P) (u : Input F P)
    (a : x.index 12=p) (b : x.index 13=p+1) (one : x.index 15=1) (three : x.index 16=3)
    (cur : x.index 14=A) (count : x.index 11=i) :
    ∃y,Runs sc u reflectOne x y 19 ∧ RowStep x y A p i := by
  let v := after sc x readSign
  obtain ⟨z,j,h⟩ := chooseSignRun sc u (x:=v) a b one three
  refine ⟨_,(straight sc u x readSign).seq (j.seq (straight sc u z nextSign)),?_,h.keep,
    h.field,h.res,?_,?_,?_,?_,?_⟩
  · intro m e
    simp only [nextSign,after,act];repeat rw [set_ne _ _ (by omega)]
    rw [h.idx]
    simp only [v,readSign,after,act];repeat rw [set_ne _ _ (by omega)]
  · change z.index 12+2=_;rw [h.idx];exact congrArg (·+2) a
  · change z.index 13+2=_;rw [h.idx];exact congrArg (·+2) b
  · change z.index 14=_;rw [h.idx];exact congrArg (·+1) cur
  · change z.index 11=_;rw [h.idx];exact congrArg (·+1) count
  change value z p=onRow _ _
  rw [h.read]
  change onRow (x.index (x.index 14)) (key x p)=_
  rw [cur]

#print axioms chooseSignRun
#print axioms reflectOneRun

end PortShadow
