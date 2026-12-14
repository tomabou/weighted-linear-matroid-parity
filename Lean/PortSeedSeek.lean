import PortSeedTwice

/-! A one-way address finger. Moving to label i costs only its
difference from the previous label, not a fresh unary multiplication. -/
namespace PortSeedPair
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortLaunch.Records (ptr)
set_option maxHeartbeats 800000

variable {F P : Type} {u : Input F P} {x y z : Ctrl F P}
  {p q a b c i j k : Nat} {r s : Bool}

def bump : List Atom := [.inc 78,.inc 77,.inc 77]
def seek := block [.get 79 75] ;;ₚ loop (.le 79 78) (block bump)
def sender (row : Bool) := seek ;;ₚ pair row

structure Moving (x y : Ctrl F P) (a : Nat) : Prop where
  keep : ∀ i, i<77 ∨ 79<i → y.index i=x.index i
  ptr : y.index 77=x.index 77+2*a
  label : y.index 78=x.index 78+a
  stop : y.index 79=x.index (x.index 75)
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

structure Emitted (x y : Ctrl F P) (p i : Nat) (row : Bool) : Prop
    extends Frame x y (x.index 70) (x.index 70+12) plain where
  data : Both y (x.index 70) (x.index 72) (x.index 71) (ptr p i)
    (x.index (root true row)) (x.index (root false row)) row
  pos : y.index 70=x.index 70+12
  leaf : y.index 72=x.index 72+2
  parent : y.index 71=x.index 71+4
  current : y.index 75=x.index 75+1
  stop : y.index 76=x.index 76
  physical : y.index 77=ptr p i
  name : y.index 78=i

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

omit [DecidableEq F] [DecidableLE P] in
theorem Moving.more (h : Moving x y a) (sc : Scalars P) :
    Moving x (after sc y bump) (a+1) := by
  refine ⟨?_,?_,congrArg Nat.succ h.label,h.stop,h.val,h.field,h.res⟩
  · intro i hi
    simp [after,bump,act,setI,put,show i≠77 by omega,show i≠78 by omega,h.keep i hi]
  change y.index 77+2=_
  rw [h.ptr];omega

theorem seekRun (sc : Scalars P) (u : Input F P)
    (to : x.index (x.index 75)=i) (inc : x.index 78≤i) :
    ∃ y, Runs sc u seek x y (5*(i-x.index 78)+2) ∧ Moving x y (i-x.index 78) := by
  let w := setI x 79 (x.index (x.index 75))
  have first : Moving x w 0 :=
    ⟨fun _ a=>set_ne _ _ (by omega),rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨y,g,e⟩ := iterate (sc:=sc) (u:=u) (n:=i-x.index 78) (d:=.le 79 78)
    (body:=block bump) (k:=3) (fun a y => Moving x y a) first
    (fun a m z h => ⟨by rw [test,h.stop,to,h.label];omega,
      _,straight sc u z bump,h.more sc⟩)
    (fun z h => by rw [test,h.stop,to,h.label];omega)
  exact ⟨y,((straight sc u x [.get 79 75]).seq g).mono (by change 1+_≤_;omega),e⟩

theorem senderRun (sc : Scalars P) (u : Input F P) (row : Bool)
    (hi : 100≤x.index 70) (to : x.index (x.index 75)=i) (inc : x.index 78≤i)
    (pos : x.index 77=ptr p (x.index 78)) :
    ∃ y, Runs sc u (sender row) x y (5*(i-x.index 78)+53) ∧ Emitted x y p i row := by
  obtain ⟨w,g,m⟩ := seekRun sc u to inc
  have place := m.keep 70 (by decide)
  have now : w.index 77=ptr p i := by rw [m.ptr,pos];unfold ptr;omega
  obtain ⟨y,a,b⟩ := pairRun sc u row (x:=w) (by omega)
  have e := b.data
  have alt (r : Bool) : 79<root r row := (rootBounds _ _).1
  rw [place,m.keep 72 (by decide),m.keep 71 (by decide),now,
    m.keep _ (.inr (alt true)),m.keep _ (.inr (alt false))] at e
  refine ⟨y,(g.seq a).mono (by omega),
    ⟨?_,b.val.trans m.val,b.field.trans m.field,b.res.trans m.res⟩,e,
    b.pos.trans (congrArg (·+12) place),b.leaf.trans (congrArg (·+2) (m.keep 72 (by decide))),
    b.parent.trans (congrArg (·+4) (m.keep 71 (by decide))),
    b.current.trans (congrArg Nat.succ (m.keep 75 (by decide))),
    b.stop.trans (m.keep 76 (by decide)),b.ptr.trans now,?_⟩
  · intro j l d
    exact (b.keep j l (by omega)).trans (m.keep j (by unfold plain at l;omega))
  rw [b.name,m.label];omega

#print axioms Moving.more
#print axioms seekRun
#print axioms senderRun

end PortSeedPair
