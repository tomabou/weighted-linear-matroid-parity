import StencilCode
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
Seek an arbitrary column without integer addition or multiplication.
A row pointer is advanced q times through a read-only stride-w skip
link, then r times by an increment. A small descriptor holds q and r
with q*w+r=j. All live cells except 10,11 and the target are kept.
-/
namespace StencilSeek
open Lean.Grind StencilCode ParityMachine
open RollCode (Tape setI)
variable {F : Type} [Field F] [DecidableEq F]
  {x y z : Tape F} {a d p n w i j q r : Nat}

def Free (a k : Nat) : Prop := k≠10 ∧ k≠11 ∧ k≠a
def Safe (a : Nat) : Prop := 13≤a ∧ a≤17
def lap (a : Nat) (jump : Bool) : List Atom :=
  [if jump then .get a a else .inc a,.inc 10]
def loop (a : Nat) (jump : Bool) : Cmd := .loop 10 11 (block (lap a jump))

structure Keep (a : Nat) (x y : Tape F) : Prop where
  mem : y.mem=x.mem
  fixed : ∀ k, Free a k → y.ix k=x.ix k

omit [Field F] [DecidableEq F] in
theorem Keep.high (s : Keep a x y) (h : Safe a) (k : Nat) (hi : 22≤k) : y.ix k=x.ix k :=
  s.fixed _ (by unfold Free;unfold Safe at h;omega)

omit [Field F] [DecidableEq F] in
theorem Keep.trans (s : Keep a x y) (t : Keep a y z) : Keep a x z :=
  ⟨t.mem.trans s.mem,fun k h => (t.fixed k h).trans (s.fixed k h)⟩

structure State (a p n w i : Nat) (x y : Tape F) : Prop extends Keep a x y where
  atPtr : y.ix a=p+i*w
  count : y.ix 10=i
  limit : y.ix 11=n

def Link (x : Tape F) (p n w : Nat) :=
  ∀ i, i<n → x.ix (p+i*w)=p+(i+1)*w

omit [DecidableEq F] in
theorem step (safe : Safe a) (lo : 22≤p) (jump : Bool)
    (valid : if jump then Link x p n w else w=1)
    (s : State a p n w i x y) (lt : i<n) :
    State a p n w (i+1) x (after y (lap a jump)) := by
  have hi : a≠10 ∧ a≠11 := by unfold Safe at safe;omega
  have cnt := s.count
  have ptr := s.atPtr
  have lim := s.limit
  refine ⟨⟨by cases jump <;> exact s.mem,?_⟩,?_,?_,?_⟩
  · intro k h
    have fixed := s.fixed k h
    obtain ⟨n1,_,n3⟩ := h
    cases jump <;> simp only [lap,after,act,setI,put,Bool.false_eq_true,if_true,if_false,
      n1,n3,fixed]
  · cases jump with
    | false =>
      change w=1 at valid
      simp [lap,after,act,setI,put,ptr,hi.1,valid,Nat.add_assoc]
    | true =>
      change Link x p n w at valid
      simp only [lap,after,act,setI,put,if_true,hi.1,if_false,ptr]
      rw [s.toKeep.high safe _ (by omega),valid _ lt]
  · cases jump <;> simp [lap,after,act,setI,put,Ne.symm hi.1,cnt]
  cases jump <;> simp [lap,after,act,setI,put,Ne.symm hi.2,lim]

theorem walk (safe : Safe a) (lo : 22≤p) (jump : Bool)
    (valid : if jump then Link x p n w else w=1)
    (start : x.ix a=p) (count : x.ix 10=0) (limit : x.ix 11=n) :
    ∃ y, Runs (loop a jump) x y (4*n+1) ∧ Keep a x y ∧ y.ix a=p+n*w := by
  have first : State a p n w 0 x x :=
    ⟨⟨rfl,fun _ _ => rfl⟩,by simpa using start,count,limit⟩
  obtain ⟨y,g,s⟩ := iterate (i:=10) (j:=11) (n:=n) (k:=2) (body:=block (lap a jump))
    (fun i y => State a p n w i x y) first
    (fun _ lt z h => ⟨by rw [h.count,h.limit];exact lt,_,straight z _,step safe lo jump valid h lt⟩)
    (fun _ h => by rw [h.count,h.limit];exact Nat.le_refl _)
  exact ⟨y,g.mono (by omega),s.toKeep,s.atPtr⟩

def first (d : Nat) : List Atom := [.get 11 d,.set 10 0]
def second (d : Nat) : List Atom := [.mov 10 d,.inc 10,.get 11 10,.set 10 0]
def cmd (a d : Nat) :=
  (block (first d) ;;ₜ loop a true) ;;ₜ (block (second d) ;;ₜ loop a false)
def cost (q r : Nat) := 8+4*q+4*r

theorem run (safe : Safe a) (lo : 22≤p) (free : Free a d) (start : x.ix a=p)
    (h : 22≤x.ix d) (major : x.ix (x.ix d)=q) (minor : x.ix (x.ix d+1)=r)
    (valid : Link x p q w) (eq : j=q*w+r) :
    ∃ y, Runs (cmd a d) x y (cost q r) ∧ Keep a x y ∧ y.ix a=p+j := by
  let f := after x (first d)
  have hi : a≠10 ∧ a≠11 := by unfold Safe at safe;omega
  have fk : Keep a x f := by
    refine ⟨rfl,?_⟩
    intro k ok
    simp [f,first,after,act,setI,put,ok.1,ok.2.1]
  have fl : Link f p q w := fun i lt =>
    (fk.high safe _ (by omega)).trans (valid i lt)
  have fa : f.ix a=p := by simp [f,first,after,act,setI,put,hi.1,hi.2,start]
  obtain ⟨y,u,yk,ya⟩ := walk safe lo true fl fa rfl (show f.ix 11=q from major)
  let v := after y (second d)
  have vk : Keep a y v := by
    refine ⟨rfl,?_⟩
    intro k ok
    simp [v,second,after,act,setI,put,ok.1,ok.2.1]
  have va : v.ix a=p+q*w := by simp [v,second,after,act,setI,put,hi.1,hi.2,ya]
  have yl : Keep a x y := fk.trans yk
  have vr : v.ix 11=r := by
    have yd := yl.fixed _ free
    have yt := yl.high safe (x.ix d+1) (by omega)
    simp [v,second,after,act,setI,put,yd,show x.ix d+1≠10 by omega,yt,minor]
  obtain ⟨z,b,zk,za⟩ := walk safe (show 22≤p+q*w by omega) false
    (show (1:Nat)=1 from rfl) va rfl vr
  refine ⟨z,(((straight x (first d)).seq u).seq ((straight y (second d)).seq b)).mono ?_,
    (yl.trans vk).trans zk,?_⟩
  · simp [first,second,cost];omega
  rw [za,Nat.mul_one,Nat.add_assoc,eq]

#print axioms walk
#print axioms run
end StencilSeek
