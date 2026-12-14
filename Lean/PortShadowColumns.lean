import PortShadowColumn
/-! Linear conversion to column convention in a single pass over
the original names, including both real and dummy coordinates. -/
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

def beginRows : List Atom := [.mov 14 12,.mov 12 23,.mov 13 23,.inc 13,
  .lit 11 0,.lit 15 1,.lit 16 3]
def columns := block beginRows ;;ₚ loop (.le 1 11) reflectOne

structure Reflected (x y : Ctrl F P) (A D i : Nat) : Prop where
  same : ∀ j,j<10 ∨ 16<j → y.index j=x.index j
  val : ∀ j,j<D ∨ D+2*i≤j → y.value j=x.value j
  field : y.field=x.field
  res : y.result=x.result
  read : ∀ j<i,key y (ptr D j)=onRow (x.index (A+j)) (key x (ptr D j))

structure Reflecting (x y : Ctrl F P) (A D i : Nat) : Prop extends Reflected x y A D i where
  count : y.index 11=i
  left : y.index 12=ptr D i
  right : y.index 13=ptr D i+1
  src : y.index 14=A+i
  one : y.index 15=1
  three : y.index 16=3

theorem Reflecting.next (sc : Scalars P) (u : Input F P) (m : Reflecting x y A D i)
    (lo : 49≤A) : ∃z,Runs sc u reflectOne y z 19 ∧ Reflecting x z A D (i+1) := by
  obtain ⟨z,j,e⟩ := reflectOneRun sc u m.left m.right m.one m.three m.src m.count
  refine ⟨z,j,⟨fun j h=>(e.same j (by omega)).trans (m.same j h),
    fun j h=>(e.val j (by unfold ptr;omega)).trans (m.val j (by omega)),
    e.field.trans m.field,e.res.trans m.res,?_⟩,e.count,?_,?_,?_,
    (e.same 15 (by decide)).trans m.one,(e.same 16 (by decide)).trans m.three⟩
  · intro j lt
    by_cases a : j=i
    · subst j
      rw [e.read,m.same _ (by omega)]
      unfold key
      rw [m.val _ (by unfold ptr;omega),m.val _ (by unfold ptr;omega)]
    refine Eq.trans ?_ (m.read j (by omega))
    unfold key
    rw [e.val _ (by unfold ptr;omega),e.val _ (by unfold ptr;omega)]
  · rw [e.left];unfold ptr;omega
  · rw [e.right];unfold ptr;omega
  · rw [e.src];omega

theorem columnsRun (sc : Scalars P) (u : Input F P)
    (size : x.index 1=N) (cur : x.index 12=A) (dst : x.index 23=D) (lo : 49≤A) :
    ∃ y,Runs sc u columns x y (7+(N*21+1)) ∧ Reflected x y A D N := by
  let v := after sc x beginRows
  let I (i : Nat) (y : Ctrl F P) := Reflecting x y A D i
  have init : I 0 v := by
    refine ⟨⟨?_,fun _ _=>rfl,rfl,rfl,fun _ h=>False.elim (by omega)⟩,rfl,
      dst,congrArg (·+1) dst,cur,rfl,rfl⟩
    intro j e
    simp only [v,beginRows,after,act];repeat rw [set_ne _ _ (by omega)]
  obtain ⟨y,p,w⟩ := iterate (sc:=sc) (u:=u) (n:=N) (k:=19) (d:=.le 1 11)
    (body:=reflectOne) I init
    (fun i _ _ h=>⟨by rw [test,h.count,h.same _ (by decide),size];omega,
      h.next sc u lo⟩)
    (fun _ h=>by rw [test,h.count,h.same _ (by decide),size];omega)
  exact ⟨y,(straight sc u x beginRows).seq p,w.toReflected⟩

#print axioms Reflecting.next
#print axioms columnsRun

end PortShadow
