import PortSeedSweep

/-! Load the four frozen roots from their actual bank footers.
The reverse address calculation costs 39N+11 once per snapshot,
not once per sender. Register 97 still points after the last bank. -/
namespace PortSeedPair
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortRecordBank (start top)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

variable {F P : Type} {x y z : Ctrl F P} {n R i j k : Nat}

def reset : List Atom := [.mov 80 97,.dec 80,.mov 81 80,.mov 82 80,.mov 83 80,.lit 78 0]
def pitch : List Atom := [
  .dec 80,.dec 80,.dec 80,.dec 80,.dec 80,.dec 80,.dec 80,.dec 80,.dec 80,.dec 80,.dec 80,.dec 80,.dec 80,.dec 80,.dec 80,.dec 80,.dec 80,.dec 80,
  .dec 81,.dec 81,.dec 81,.dec 81,.dec 81,.dec 81,.dec 81,.dec 81,.dec 81,.dec 81,.dec 81,.dec 81,
  .dec 82,.dec 82,.dec 82,.dec 82,.dec 82,.dec 82,.inc 78]
def deref : List Atom := [.get 80 80,.get 81 81,.get 82 82,.get 83 83]
def roots := block reset ;;ₚ loop (.le 1 78) (block pitch) ;;ₚ block deref

def cell (R n : Nat) (direct row : Bool) := top (start R n direct (!row)) n-1

structure Safe (x y : Ctrl F P) : Prop where
  keep : ∀ j, j<78 ∨ 83<j → y.index j=x.index j
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

theorem Safe.refl (x : Ctrl F P) : Safe x x := ⟨fun _ _=>rfl,rfl,rfl,rfl⟩

theorem Safe.set (e : Safe x y) (ok : 78≤j ∧ j≤83) (k : Nat) :
    Safe x (setI y j k) :=
  ⟨fun a h => (set_ne _ _ (by omega)).trans (e.keep a h),e.val,e.field,e.res⟩

structure Back (x y : Ctrl F P) (i : Nat) : Prop extends Safe x y where
  count : y.index 78=i
  a : y.index 80=x.index 97-1-18*i
  b : y.index 81=x.index 97-1-12*i
  c : y.index 82=x.index 97-1-6*i
  d : y.index 83=x.index 97-1

variable [Field F] [IntModule P] [LE P]

theorem startAt (sc : Scalars P) (x : Ctrl F P) : Back x (after sc x reset) 0 := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl⟩
  simp only [reset,after,act]
  repeat' apply Safe.set (ok:=by decide)
  exact .refl _

theorem Back.step (sc : Scalars P) (h : Back x y i) :
    Back x (after sc y pitch) (i+1) := by
  refine ⟨?_,congrArg Nat.succ h.count,?_,?_,?_,h.d⟩
  · simp only [pitch,after,act]
    repeat' apply Safe.set (ok:=by decide)
    exact h.toSafe
  · change y.index 80-1-1-1-1-1-1-1-1-1-1-1-1-1-1-1-1-1-1=_
    rw [h.a];omega
  · change y.index 81-1-1-1-1-1-1-1-1-1-1-1-1=_
    rw [h.b];omega
  change y.index 82-1-1-1-1-1-1=_
  rw [h.c];omega

theorem cellHigh (lo : 101≤R) (d r : Bool) : 100≤cell R n d r := by
  cases d <;> cases r <;> simp [cell,start,top] <;> omega

theorem Back.read (sc : Scalars P) (h : Back x y (64*n))
    (lo : 101≤R) (floor : x.index 97=R+24*(64*n)) :
    let z := after sc y deref
    Safe x z ∧ ∀ d r,z.index (root d r)=x.index (cell R n d r) := by
  intro z
  have u : y.index 80=cell R n true false := by rw [h.a,floor];simp [cell,start,top];omega
  have v : y.index 81=cell R n true true := by rw [h.b,floor];simp [cell,start,top];omega
  have w : y.index 82=cell R n false false := by rw [h.c,floor];simp [cell,start,top];omega
  have s : y.index 83=cell R n false true := by rw [h.d,floor];simp [cell,start,top];omega
  constructor
  · simp only [z,deref,after,act]
    repeat' apply Safe.set (ok:=by decide)
    exact h.toSafe
  intro d r
  have neq (d r : Bool) (i : Nat) (m : i<100) : cell R n d r≠i := by
    have := cellHigh (n:=n) lo d r
    omega
  have val (d r : Bool) := h.keep (cell R n d r)
    (.inr (Nat.lt_of_lt_of_le (by decide) (cellHigh lo d r)))
  cases d <;> cases r <;> simp [z,deref,after,act,setI,put,root,u,v,w,s,
    neq _ _ _ (by decide : 80<100),neq _ _ _ (by decide : 81<100),neq _ _ _ (by decide : 82<100),val]

variable [DecidableEq F] [DecidableLE P]
theorem rootsRun (sc : Scalars P) (u : Input F P) (dim : x.index 1=64*n)
    (lo : 101≤R) (floor : x.index 97=R+24*(64*n)) :
    ∃ y, Runs sc u roots x y (39*(64*n)+11) ∧ Safe x y ∧
      ∀ d r,y.index (root d r)=x.index (cell R n d r) := by
  obtain ⟨y,g,e⟩ := iterate (sc:=sc) (u:=u) (n:=64*n) (d:=.le 1 78)
    (body:=block pitch) (k:=37) (fun a y => Back x y a) (startAt sc x)
    (fun a m z h => ⟨by rw [test,h.count,h.keep 1 (by decide),dim];omega,
      _,straight sc u z pitch,h.step sc⟩)
    (fun _ h => by rw [test,h.count,h.keep 1 (by decide),dim];omega)
  exact ⟨_,((straight sc u x reset).seq (g.seq (straight sc u y deref))).mono
    (by change 6+(_+4)≤_;omega),e.read sc lo floor⟩

#print axioms Safe.refl
#print axioms Safe.set
#print axioms startAt
#print axioms Back.step
#print axioms cellHigh
#print axioms Back.read
#print axioms rootsRun

end PortSeedPair
