import PortRecordCharge

/-! Seat a bottom-up builder immediately after the physical sorted array.
The class cardinality need not be available in a register: recover it by
walking the unchanged interval limits once. -/
namespace PortRecordPlace
open Lean.Grind ParityCode ParityMachine PortChart ParityRectRun

structure Quiet (x y : Ctrl F P) : Prop where
  ix : ∀ i, i<60 ∨ 100≤i → y.index i=x.index i
  val : y.value=x.value
  field : y.field=x.field
  res : y.result=x.result

def setup (l : Nat) : List Atom := [.mov 86 l,.mov 60 85,.mov 80 85,.mov 81 85,
   .mov 87 85,.lit 99 0,.lit 65 0,.lit 84 0]
def forward : List Atom := [.inc 86,.dec 80,.inc 81,.inc 81,.inc 81,.inc 81,.inc 99]
def finish : List Atom := [.mov 96 81]
def program (l r : Nat) := block (setup l) ;;ₚ loop (.le r 86) (block forward) ;;ₚ block finish

structure Cursor (x : Ctrl F P) (l i : Nat) (y : Ctrl F P) : Prop extends Quiet x y where
  first : y.index 80=x.index 85-i
  last : y.index 87=x.index 85
  pos : y.index 86=x.index l+i
  base : y.index 81=x.index 85+4*i
  size : y.index 99=i
  ptr : y.index 60=x.index 85
  z : y.index 65=0
  zz : y.index 84=0

variable {F P : Type} {x y : Ctrl F P} {l r i k : Nat}

theorem Quiet.set (e : Quiet x y) (h : 60≤k ∧ k<100) (v : Nat) : Quiet x (setI y k v) :=
  ⟨fun j a => (set_ne _ _ (by omega)).trans (e.ix j a),e.val,e.field,e.res⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P}

omit [DecidableEq F] [DecidableLE P] in
theorem initial (sc : Scalars P) (l : Nat) (x : Ctrl F P) :
    Cursor x l 0 (after sc x (setup l)) := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  simp only [setup,after,act]
  repeat' apply Quiet.set (h:=by decide)
  exact ⟨fun _ _ => rfl,rfl,rfl,rfl⟩

omit [DecidableEq F] [DecidableLE P] in
theorem Cursor.next (c : Cursor x l i y) (sc : Scalars P) :
    Cursor x l (i+1) (after sc y forward) := by
  refine ⟨?_,?_,c.last,congrArg Nat.succ c.pos,?_,congrArg Nat.succ c.size,c.ptr,c.z,c.zz⟩
  · simp only [forward,after,act]
    repeat' apply Quiet.set (h:=by decide)
    exact c.toQuiet
  · change y.index 80-1=x.index 85-(i+1)
    rw [c.first];omega
  change y.index 81+4=x.index 85+4*(i+1)
  rw [c.base];omega

omit [DecidableEq F] [DecidableLE P] in
theorem Cursor.done (c : Cursor x l i y) (sc : Scalars P) :
    Cursor x l i (after sc y finish) ∧ (after sc y finish).index 96=x.index 85+4*i :=
  ⟨⟨c.toQuiet.set (k:=96) (by decide) (y.index 81),c.first,c.last,c.pos,c.base,c.size,c.ptr,c.z,c.zz⟩,c.base⟩

theorem run (hi : r<60) (length : x.index l+k=x.index r) :
    ∃ y, Runs sc u (program l r) x y (9*k+10) ∧ Cursor x l k y ∧ y.index 96=x.index 85+4*k := by
  obtain ⟨a,v,c⟩ := iterate (sc:=sc) (u:=u) (body:=block forward) (d:=.le r 86)
    (n:=k) (k:=7) (Cursor x l) (initial sc l x)
    (fun _ lt z s => ⟨by rw [test,s.pos,s.ix _ (.inl hi)];omega,
      _,straight sc u z forward,s.next sc⟩)
    (fun z s => by rw [test,s.pos,s.ix _ (.inl hi)];omega)
  exact ⟨_,((straight sc u x (setup l)).seq (v.seq (straight sc u a finish))).mono
    (by change 8+(k*(7+2)+1+1)≤_;omega),c.done sc⟩

#print axioms Quiet.set
#print axioms initial
#print axioms Cursor.next
#print axioms Cursor.done
#print axioms run

end PortRecordPlace
