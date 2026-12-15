import WordFieldTrieBuild
import WordFieldBootNative
namespace WordRAM.FieldCPU.Trie
open Lean.Grind StencilCode
open RollCode (Tape setI)
open ParityMachine (put)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [DecidableEq F] {X Y Z : Tape F}
  {P N i j r h k : Nat}

def times (a h:Nat) : Nat→StencilCode.Cmd
  | 0=>.skip
  | k+1=>times a h k ;;ₜ StencilBump.cmd a h

theorem scale (lo:26<h) (small:r≤25) (nr:r≠7) (size:X.ix h=N) (k:Nat) :
    ∃Y,Runs (times r h k) X Y (k*(4*N+2)) ∧ Y.ix r=X.ix r+k*N ∧
      Y.mem=X.mem ∧ ∀q,q≠r→q≠7→Y.ix q=X.ix q:=by
  induction k with
  | zero=>
    simp only [times,Nat.zero_mul,Nat.add_zero]
    exact ⟨X,⟨_,.skip _,Nat.le_refl _⟩,rfl,rfl,fun _ _ _=>rfl⟩
  | succ k ih=>
    obtain ⟨Y,e,y,mem,keep⟩:=ih
    obtain ⟨Z,v,z⟩:=StencilBump.run nr (show h≠7 by omega) (by omega)
      ((keep h (by omega) (by omega)).trans size)
    rw [times,Nat.succ_mul]
    exact ⟨_,e.seq v,by rw [z.value,y,Nat.succ_mul,Nat.add_assoc],z.mem.trans mem,
      fun j a b=>(z.fixed j b a).trans (keep j a b)⟩

def rootAt (h N:Nat) := h+8+99*N
def startAt (h N:Nat) := rootAt h N + 128*N
def device (h:Nat) := block [.set 19 0,.set 25 (h+8)] ;;ₜ times 25 h 99 ;;ₜ times 19 h 64 ;;ₜ code

structure Map (h N:Nat) (X Y:Tape F) : Prop where
  keep : ∀r, r≠7→r≠19→spare r→r≠25→outside (rootAt h N) (64*N) r→Y.ix r=X.ix r
  same:Y.mem=X.mem
  root:Y.ix 25=rootAt h N
  room:Y.ix 19=64*N
  base:Y.ix 24=startAt h N
  node:∀i<64*N,Y.ix (rootAt h N+i)=rootAt h N+2*i
  leaf:∀i<64*N,Y.ix (rootAt h N+64*N+i)=i

theorem prep (lo:26<h) (big:0<N) (size:X.ix h=N) :
    ∃Y,Runs (device h) X Y (1420*N+334) ∧ Map h N X Y:=by
  let A:=after X [.set 19 0,.set 25 (h+8)]
  have fix (i:Nat) (n:i≠19) (m:i≠25) : A.ix i=X.ix i:=by simp [A,after,act,setI,ParityMachine.put,n,m]
  have q:A.ix h=N:=(fix h (by omega) (by omega)).trans size
  obtain ⟨B,e,o,b,t⟩:=scale lo (r:=25) (by decide) (by decide) q 99
  have stay:B.ix h=N:=(t _ (by omega) (by omega)).trans q
  obtain ⟨D,g,d,v,p⟩:=scale lo (r:=19) (by decide) (by decide) stay 64
  have ar:D.ix 25=rootAt h N:=by rw [p 25 (by decide) (by decide),o];rfl
  have len:D.ix 19=64*N:=by
    rw [d,t 19 (by decide) (by decide),show A.ix 19=0 by rfl,Nat.zero_add]
  have high:42≤rootAt h N:=by unfold rootAt;omega
  obtain ⟨Y,r,u⟩:=build high len ar
  have keep (i:Nat) (m:i≠7) (n:i≠19) (z:spare i) (x:i≠25) (y:outside (rootAt h N) (64*N) i) :
      Y.ix i=X.ix i := by rw [u.keep _ z y,p _ n m,t _ x m,fix _ n x]
  refine ⟨Y,((straight X [.set 19 0,.set 25 (h+8)]).seq (e.seq (g.seq r))).mono
    (by simp only [List.length_cons,List.length_nil];omega),keep,u.same.trans (v.trans b),
    (u.keep _ (by unfold spare;decide) (.inl (by omega))).trans ar,
    (u.keep _ (by unfold spare;decide) (.inl (by omega))).trans len,?_,u.node,u.leaf⟩
  rw [u.high,startAt];omega

def finish (h:Nat) := block [.mov 6 24,.mov 21 24,.mov 19 h] ;;ₜ StencilBump.cmd 21 h ;;ₜ
  .atom (.mov 22 21) ;;ₜ StencilBump.cmd 22 h ;;ₜ .atom (.mov 7 22)

structure Board (h N:Nat) (X Y:Tape F) : Prop where
  keep : ∀r,r≠6→r≠7→r≠19→r≠21→spare r→r≠25→outside (rootAt h N) (64*N) r→Y.ix r=X.ix r
  same:Y.mem=X.mem
  root:Y.ix 25=rootAt h N
  dim:Y.ix 19=N
  left:Y.ix 6=startAt h N
  middle:Y.ix 21=startAt h N+N
  right:Y.ix 7=startAt h N+2*N
  node:∀i<64*N,Y.ix (rootAt h N+i)=rootAt h N+2*i
  leaf:∀i<64*N,Y.ix (rootAt h N+64*N+i)=i

def project (h:Nat) := device h ;;ₜ finish h

theorem layout (lo:26<h) (big:0<N) (size:X.ix h=N) :
    ∃Y,Runs (project h) X Y (1428*N+343) ∧ Board h N X Y := by
  obtain ⟨A,e,p⟩:=prep lo big size
  have high:42≤rootAt h N:=by unfold rootAt;omega
  have r:A.ix h=N:=(p.keep _ (by omega) (by omega) (by unfold spare;omega) (by omega)
    (.inl (by unfold rootAt;omega))).trans size
  let B:=after A [.mov 6 24,.mov 21 24,.mov 19 h]
  have pin:B.ix h=N:=by simp [B,after,act,setI,ParityMachine.put,r,show h≠6 by omega,show h≠19 by omega,show h≠21 by omega]
  obtain ⟨D,g,s⟩:=StencilBump.run (show 21≠7 by decide) (by omega) (by omega) pin
  let E:=act D (.mov 22 21)
  have stay:E.ix h=N:=by simp [E,act,setI,ParityMachine.put,show h≠22 by omega,s.fixed h (by omega) (by omega),pin]
  obtain ⟨W,t,u⟩:=StencilBump.run (show 22≠7 by decide) (by omega) (by omega) stay
  let Y:=act W (.mov 7 22)
  have keep (i:Nat) (m:i≠7) (l:i≠21) (n:i≠22):Y.ix i=B.ix i:=by
    simp [Y,E,act,setI,ParityMachine.put,m,l,n,u.fixed i m n,s.fixed i m l]
  have retain (i:Nat) (m:i≠6) (n:i≠7) (l:i≠19) (q:i≠21) (w:i≠22):Y.ix i=A.ix i:=by
    rw [keep _ n q w];simp [B,after,act,setI,ParityMachine.put,m,l,q]
  have b:B.ix 21=startAt h N:=p.base
  refine ⟨Y,(e.seq ((straight A [.mov 6 24,.mov 21 24,.mov 19 h]).seq (g.seq
    ((Runs.atom D (.mov 22 21)).seq (t.seq (Runs.atom W (.mov 7 22))))))).mono
    (by simp only [List.length_cons,List.length_nil,StencilBump.fee];omega),?_,u.mem.trans (s.mem.trans p.same),
    (retain _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.root,?_,?_,?_,?_,?_,?_⟩
  · intro i a f k l m n o
    exact (retain _ a f k l (by unfold spare at m;omega)).trans (p.keep _ f k m n o)
  · rw [keep _ (by decide) (by decide) (by decide)]
    simp [B,after,act,setI,ParityMachine.put,show h≠6 by omega,show h≠21 by omega,r]
  · rw [keep _ (by decide) (by decide) (by decide)];exact p.base
  · change W.ix 21=_
    rw [u.fixed _ (by decide) (by decide)]
    change D.ix 21=_
    rw [s.value,b]
  · change W.ix 22=_
    rw [u.value]
    change D.ix 21+N=_
    rw [s.value,b];omega
  · intro i m;rw [retain _ (by omega) (by omega) (by omega) (by omega) (by omega),p.node _ m]
  intro i m;rw [retain _ (by omega) (by omega) (by omega) (by omega) (by omega),p.leaf _ m]

#print axioms layout
end WordRAM.FieldCPU.Trie
