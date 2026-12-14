import PortLaunchRecordPair
namespace PortLaunch.Records
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart

variable {F P : Type} {x y z : Ctrl F P} {p N k : Nat}

def initOps : List Atom := [.lit 17 16,.mov 18 24,.lit 22 0]
def shiftOps : List Atom := [.inc 17,.inc 18,.inc 22]
def readyOps : List Atom := [.mov 23 18,.lit 22 0,.lit 20 0,.lit 19 1]
def prepare := block initOps ;;ₚ loop (.le 1 22) (block shiftOps) ;;ₚ block readyOps
def cmd := prepare ;;ₚ loop (.le 1 22) pair
def fee (N : Nat) := 13*N+10

structure Shift (p N : Nat) (x : Ctrl F P) (k : Nat) (y : Ctrl F P) : Prop where
  kept : Frame (p+N) N x y
  width : y.index 1=N
  src : y.index 17=16+k
  dst : y.index 18=p+k
  atWord : y.index 22=k

theorem Frame.refl (p N : Nat) (x : Ctrl F P) : Frame p N x x :=
  ⟨fun _ _ _ => rfl,fun _ _ => rfl,rfl,rfl⟩

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

omit [DecidableEq F] [DecidableLE P] in
theorem start (sc : Scalars P) (w : x.index 1=N) (m : x.index 24=p) :
    Shift p N x 0 (after sc x initOps) := by
  refine ⟨?_,w,rfl,m,rfl⟩
  simp only [initOps,after,act]
  repeat' apply Frame.set (ok:=by omega)
  exact .refl _ _ _

omit [DecidableEq F] [DecidableLE P] in
theorem shift (sc : Scalars P) (s : Shift p N x k y) :
    Shift p N x (k+1) (after sc y shiftOps) := by
  refine ⟨?_,s.width,congrArg Nat.succ s.src,congrArg Nat.succ s.dst,congrArg Nat.succ s.atWord⟩
  simp only [shiftOps,after,act]
  repeat' apply Frame.set (ok:=by omega)
  exact s.kept

omit [DecidableEq F] [DecidableLE P] in
theorem ready (sc : Scalars P) (s : Shift p N x N y) (lo : 27≤p) (hi : 16+2*N≤p) :
    Cursor (p+N) N x (after sc y readyOps) 0 1 0 := by
  refine ⟨?_,fun _ h => False.elim (by omega),by omega,by omega,
    s.width,s.src,s.dst,rfl,rfl,rfl,s.dst⟩
  simp only [readyOps,after,act]
  repeat' apply Frame.set (ok:=by omega)
  exact s.kept

theorem prepared (sc : Scalars P) (u : Input F P) (w : x.index 1=N) (m : x.index 24=p)
    (lo : 27≤p) (hi : 16+2*N≤p) :
    ∃ y, Runs sc u prepare x y (5*N+8) ∧ Cursor (p+N) N x y 0 1 0 := by
  obtain ⟨y,r,h⟩ := iterate (n:=N) (k:=3) (body:=block shiftOps) (d:=.le 1 22)
    (sc:=sc) (u:=u) (Shift p N x) (start sc w m)
    (fun i lt y a => ⟨by rw [test,a.width,a.atWord];omega,
      _,straight sc u y shiftOps,shift sc a⟩)
    (fun y a => by rw [test,a.width,a.atWord];omega)
  exact ⟨_,((straight sc u x initOps).seq (r.seq (straight sc u y readyOps))).mono
    (by change 3+(N*(3+2)+1+4) ≤ _;omega),ready sc h lo hi⟩

theorem run (sc : Scalars P) (u : Input F P) (w : x.index 1=N) (m : x.index 24=p)
    (lo : 27≤p) (hi : 16+2*N≤p) (dim : N%4=0) :
    ∃ y, Runs sc u cmd x y (fee N) ∧ Frame (p+N) N x y ∧ Loaded (p+N) N y := by
  obtain ⟨y,r,c⟩ := prepared sc u w m lo hi
  let I (k : Nat) (y : Ctrl F P) := Cursor (p+N) N x y (4*k) (k+1) (2*k)
  obtain ⟨z,q,e⟩ := iterate (n:=N/4) (k:=27) (body:=pair) (d:=.le 1 22)
    (sc:=sc) (u:=u) I c
    (fun i lt y a => ⟨by rw [test,a.width,a.step];omega,a.pairRun sc u (by omega)⟩)
    (fun y a => by rw [test,a.width,a.step];omega)
  unfold I at e
  rw [show 4*(N/4)=N by omega] at e
  exact ⟨_,(r.seq q).mono (by unfold fee;omega),e.frame,e.loaded⟩

#print axioms Frame.refl
#print axioms start
#print axioms shift
#print axioms ready
#print axioms prepared
#print axioms run

end PortLaunch.Records
