import PortRecordBuilt

/-! Recover the sorted base and cardinality from the bank's physical
root cell and saved compact endpoints, and advance the high-water
cursor by one fixed bank stride (6*N). -/
namespace PortRecordPlace
open Lean.Grind ParityCode ParityMachine PortChart ParityRectRun

def head (l : Nat) : List Atom :=
  [.mov 91 l,.mov 89 60,.lit 90 0,.mov 87 58,.lit 86 0]
def scan : List Atom := [.dec 89,.dec 89,.dec 89,.dec 89,.dec 89,.inc 90,.inc 91]
def stride : List Atom := [.inc 87,.inc 87,.inc 87,.inc 87,.inc 87,.inc 87,.inc 86]
def hop (l r : Nat) :=
  block (head l) ;;ₚ loop (.le r 91) (block scan) ;;ₚ loop (.le 1 86) (block stride)

structure Path (x : Ctrl F P) (l i j : Nat) (y : Ctrl F P) : Prop extends Quiet x y where
  root : y.index 60=x.index 60
  stop : y.index 87=x.index 58+6*j
  index : y.index 86=j
  labels : y.index 89=x.index 60-5*i
  size : y.index 90=i
  atWord : y.index 91=x.index l+i

variable {F P : Type} {x y : Ctrl F P} {l r i j k : Nat}
  [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {u : Input F P}

omit [DecidableEq F] [DecidableLE P] in
theorem beginPath (sc : Scalars P) (l : Nat) (x : Ctrl F P) :
    Path x l 0 0 (after sc x (head l)) := by
  refine ⟨?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  simp only [head,after,act]
  repeat' apply Quiet.set (h:=by decide)
  exact ⟨fun _ _ => rfl,rfl,rfl,rfl⟩

omit [DecidableEq F] [DecidableLE P] in
theorem Path.rewind (p : Path x l i j y) (sc : Scalars P) :
    Path x l (i+1) j (after sc y scan) := by
  refine ⟨?_,p.root,p.stop,p.index,?_,congrArg Nat.succ p.size,congrArg Nat.succ p.atWord⟩
  · simp only [scan,after,act]
    repeat' apply Quiet.set (h:=by decide)
    exact p.toQuiet
  change y.index 89-1-1-1-1-1=x.index 60-5*(i+1)
  rw [p.labels];omega

omit [DecidableEq F] [DecidableLE P] in
theorem Path.stretch (p : Path x l i j y) (sc : Scalars P) :
    Path x l i (j+1) (after sc y stride) := by
  refine ⟨?_,p.root,?_,congrArg Nat.succ p.index,p.labels,p.size,p.atWord⟩
  · simp only [stride,after,act]
    repeat' apply Quiet.set (h:=by decide)
    exact p.toQuiet
  change y.index 87+6=x.index 58+6*(j+1)
  rw [p.stop];omega

theorem hopRun (hi : r<60) (length : x.index l+k=x.index r) :
    ∃ y, Runs sc u (hop l r) x y (9*k+9*x.index 1+7) ∧ Path x l k (x.index 1) y := by
  obtain ⟨a,h,p⟩ := iterate (sc:=sc) (u:=u) (body:=block scan) (d:=.le r 91)
    (n:=k) (k:=7) (fun i => Path x l i 0) (beginPath sc l x)
    (fun _ lt _ b => ⟨by rw [test,b.atWord,b.ix _ (.inl hi)];omega,
      _,straight sc u _ scan,b.rewind sc⟩)
    (fun _ b => by rw [test,b.atWord,b.ix _ (.inl hi)];omega)
  obtain ⟨z,q,w⟩ := iterate (sc:=sc) (u:=u) (body:=block stride) (d:=.le 1 86)
    (n:=x.index 1) (k:=7) (Path x l k) p
    (fun _ lt _ b => ⟨by rw [test,b.index,b.ix _ (by decide)];omega,
      _,straight sc u _ stride,b.stretch sc⟩)
    (fun _ b => by rw [test,b.index,b.ix _ (by decide)];omega)
  exact ⟨_,((straight sc u x (head l)).seq (h.seq q)).mono
    (by change 5+(k*(7+2)+1+(x.index 1*(7+2)+1))≤_;omega),w⟩

#print axioms beginPath
#print axioms Path.rewind
#print axioms Path.stretch
#print axioms hopRun

end PortRecordPlace
