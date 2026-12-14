import PortClockWord

/-! Linear signed-height sweep over a raw physical name interval, not
over all pairs. The same program supports any combination of plus,
idle and minus roles. Slot addresses, field coefficients, role codes,
and all values off this interval are left untouched. -/
namespace PortClockShift
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open ParityPrice (Lex half)
open ParityGuard (Role move)
open PortIndexPacket (price)
open PortLaunch.Records (ptr)
open TensorBlocks (Table)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1300000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {x y z w : Ctrl F P} {u : Input F P} {sc : Scalars P} {δ : Lex P}
  {B T M p i j k : Nat}
variable {s : Nat → Role}

def openSweep : List Atom := [.lit 11 0,.mov 12 36,.mov 13 23,.lit 15 1,.lit 16 0]
def readNext : List Atom := [.get 14 12,.inc 12,.inc 11]
def each := block readNext ;;ₚ changeOne
def sweep := block openSweep ;;ₚ loop (.le 35 11) each

structure Span (x y : Ctrl F P) (p count : Nat) (s : Nat → Role) : Prop where
  keep : ∀ j,j<11 ∨ 16<j → y.index j=x.index j
  val : ∀ j,j<p ∨ p+2*count≤j → y.value j=x.value j
  field : y.field=x.field
  res : y.result=x.result
  changed : ∀ j,j<count → price y (ptr p j)=move (s j) (price x (ptr p j)) (price x 12)

structure Counter (x y : Ctrl F P) (p B count : Nat) (s : Nat → Role) : Prop
    extends Span x y p count s where
  cursor : y.index 11=count
  atRole : y.index 12=B+count
  atPoint : y.index 13=ptr p count
  one : y.index 15=1
  zero : y.index 16=0

theorem start (sc : Scalars P) (s : Nat → Role) (x : Ctrl F P) :
    Counter x (after sc x openSweep) (x.index 23) (x.index 36) 0 s := by
  refine ⟨⟨?_,fun _ _=>rfl,rfl,rfl,fun _ _=>by omega⟩,rfl,rfl,rfl,rfl,rfl⟩
  intro j h
  simp [openSweep,after,act,setI,put,show j≠11 by omega,show j≠12 by omega,show j≠13 by omega,
    show j≠15 by omega,show j≠16 by omega]

theorem next (sc : Scalars P) (u : Input F P) (h : Counter x y p B i s)
    (lo : 16≤p) (high : 17≤B) (label : x.index (B+i)=code (s i)) :
    ∃ z, Runs sc u each y z 13 ∧ Counter x z p B (i+1) s := by
  let w := after sc y readNext
  have lab : w.index 14=code (s i) := by
    change y.index (y.index 12)=_
    rw [h.atRole,h.keep _ (by omega),label]
  have addr : w.index 13=ptr p i := h.atPoint
  have low : 16≤w.index 13 := by rw [addr];unfold ptr;omega
  obtain ⟨z,k,m⟩ := changeRun sc u (s i) lab h.one h.zero low
  have idx (j) (v : j<11 ∨ 16<j) : z.index j=x.index j := by
    rw [m.kept _ (by omega)]
    simp [w,readNext,after,act,setI,put,show j≠14 by omega,show j≠12 by omega,
      show j≠11 by omega,h.keep j v]
  have stay (j) (a : j<ptr p i ∨ ptr p i+2≤j) : z.value j=y.value j :=
    m.val _ (by rw [addr];exact a)
  refine ⟨z,(straight sc u y readNext).seq k,⟨idx,?_,m.field.trans h.field,m.result.trans h.res,?_⟩,
    (m.kept _ (by decide)).trans (congrArg Nat.succ h.cursor),
    (m.kept _ (by decide)).trans (congrArg Nat.succ h.atRole),?_,
    (m.kept _ (by decide)).trans h.one,(m.kept _ (by decide)).trans h.zero⟩
  · intro j e
    exact (stay _ (by unfold ptr;omega)).trans (h.val _ (by omega))
  · intro j e
    by_cases a : j=i
    · subst j
      have eq := m.step
      rw [addr] at eq
      change price z (ptr p i)=move (s i) (price y (ptr p i)) (price y 12) at eq
      have still (r) (k : r=ptr p i ∨ r=12) : price y r=price x r := by
        unfold price
        rw [h.val _ (by unfold ptr at k;omega),h.val _ (by unfold ptr at k;omega)]
      rw [eq,still _ (.inl rfl),still _ (.inr rfl)]
    have j₀ : price z (ptr p j)=price y (ptr p j) := by
      unfold price
      rw [stay _ (by unfold ptr;omega),stay _ (by unfold ptr;omega)]
    exact j₀.trans (h.changed _ (by omega))
  rw [m.next,addr]
  unfold ptr;omega

theorem sweepRun (sc : Scalars P) (u : Input F P) (s : Nat → Role)
    (pt : x.index 23=p) (dest : x.index 36=B) (size : x.index 35=M)
    (lo : 16≤p) (high : 17≤B) (labels : ∀ i,i<M → x.index (B+i)=code (s i)) :
    ∃ y,Runs sc u sweep x y (15*M+6) ∧ Span x y p M s := by
  have f := start sc s x
  rw [pt,dest] at f
  obtain ⟨y,k,a⟩ := iterate (sc:=sc) (u:=u) (n:=M) (k:=13) (d:=.le 35 11)
    (body:=each) (fun i y => Counter x y p B i s) f
    (fun i lt _ h=>⟨by rw [test,h.cursor,h.keep _ (by decide),size];omega,
      next sc u h lo high (labels i lt)⟩)
    (fun _ h=>by rw [test,h.cursor,h.keep _ (by decide),size];omega)
  exact ⟨y,((straight sc u x openSweep).seq k).mono (by change 5+_≤_;omega),a.toSpan⟩

#print axioms start
#print axioms next
#print axioms sweepRun

end PortClockShift
