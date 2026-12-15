import WordThreadWriter

/-! Compile a sender tree without a size-indexed pointer template.
Jobs form an append-only LIFO list. A tortoise/hare walk locates
the median of a half-open interval of sorted pairs. -/
namespace WordRAM.Native.Consult.Build
open Ordinary ParityCode Lean.Grind FieldCPU Threaded Mixed
open WordFredman StencilCode
open RollCode (Tape setI)
open ParityMachine (put)
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2200000
set_option maxRecDepth 6200
variable {F : Type} [Field F] [DecidableEq F]
    {X Y Z W : Tape F} {b f m n d off source limit p q s a l r t g k v base : Nat}
    {xs ys : List Cell} {ρ : State b f}

abbrev quiet (i : Nat) := i<7 ∨ i=9 ∨ 27≤i
def pop := [Atom.get 11 7,.inc 7,.get 12 7,.inc 7,.get 13 7,.inc 7,.get 7 7,
  .mov 14 10,.save 13 10,.save 10 19,.inc 10]
def enter := [Atom.mov 10 14,.mov 15 11,.mov 16 11,.inc 16,.inc 16,.save 13 8]
def stride := [Atom.inc 15,.inc 15,.inc 16,.inc 16,.inc 16,.inc 16]
def prep := [Atom.get 17 15,.mov 21 15,.inc 21,.get 18 21,.inc 21,
  .mov 22 8,.inc 22,.inc 22,.inc 22,.mov 23 22,.inc 23]
def emit (src : List Nat) := src.flatMap (fun j => [Atom.save 8 j,.inc 8])
def node := emit [20,17,18,19,19]
def right := emit [21,12,22,7]
def left := emit [11,15,23,24]
def spawn := block node ;;ₜ block [.mov 24 8] ;;ₜ block right ;;ₜ
  block [.mov 7 8] ;;ₜ block left ;;ₜ block [.mov 11 12]

def forkCode := (block enter ;;ₜ .loop 16 12 (block stride)) ;;ₜ block prep ;;ₜ
  spawn
def action := block pop ;;ₜ .loop 11 12 forkCode
def cmd := StencilCode.Cmd.loop 19 7 action

structure Job (X : Tape F) (a l r p q : Nat) : Prop where
  first : X.ix a=l
  last : X.ix (a+1)=r
  ptr : X.ix (a+2)=p
  tail : X.ix (a+3)=q

structure Arrive (X Y : Tape F) (l r p q : Nat) : Prop where
  keep : ∀j, quiet j → j≠p → j≠X.ix 10 → Y.ix j=X.ix j
  mem : Y.mem=X.mem
  stack : Y.ix 7=q
  free : Y.ix 8=X.ix 8
  leaf : Y.ix 10=X.ix 10+1
  start : Y.ix 11=l
  stop : Y.ix 12=r
  ptr : Y.ix 13=p
  old : Y.ix 14=X.ix 10
  zero : Y.ix 19=0
  unit : Y.ix 20=1
  target : Y.ix p=X.ix 10
  terminal : Y.ix (X.ix 10)=0

theorem arrive (job : Job X (X.ix 7) l r p q) (high : 27≤X.ix 7)
    (lo : 27≤p) (sep : p<X.ix 10) (z : X.ix 19=0) (u : X.ix 20=1) :
    Arrive X (after X pop) l r p q := by
  have ⟨a,b,c,d⟩ := job
  constructor
  · intro j hj hp hx
    simp [pop,after,act,setI,ParityMachine.put,a,b,c,d,hx] <;> unfold quiet at hj <;> grind
  all_goals simp [pop,after,act,setI,ParityMachine.put,a,b,c,d,z,u] <;> grind

structure Scan (X Y : Tape F) (p t : Nat) : Prop where
  keep : ∀j, j≠10 → j≠15 → j≠16 → j≠p → Y.ix j=X.ix j
  mem : Y.mem=X.mem
  rewind : Y.ix 10=X.ix 14
  slow : Y.ix 15=X.ix 11+2*t
  fast : Y.ix 16=X.ix 11+2+4*t
  mark : Y.ix p=X.ix 8

theorem beginScan (ptr : X.ix 13=p) (lo : 27≤p) :
    Scan X (after X enter) p 0 := by
  constructor
  · intro j a b c e
    simp [enter,after,act,setI,ParityMachine.put,ptr,a,b,c,e]
  all_goals simp [enter,after,act,setI,ParityMachine.put,ptr] <;> grind

theorem Scan.stride (pr : Scan X Y p t) (lo : 27≤p) :
    Scan X (after Y Build.stride) p (t+1) := by
  constructor
  · intro j a b c e
    simp [Build.stride,after,act,setI,ParityMachine.put,b,c,pr.keep j a b c e]
  · exact pr.mem
  · exact pr.rewind
  · simp [Build.stride,after,act,setI,ParityMachine.put,pr.slow];omega
  · simp [Build.stride,after,act,setI,ParityMachine.put,pr.fast];omega
  simp [Build.stride,after,act,setI,ParityMachine.put,show p≠15 by omega,show p≠16 by omega,pr.mark]

theorem median (ptr : X.ix 13=p) (lo : 27≤p) (last : X.ix 12=X.ix 11+2*n) :
    ∃ Y, Runs (block enter ;;ₜ .loop 16 12 (block stride)) X Y (8*(n/2)+7) ∧
      Scan X Y p (n/2) := by
  have e : Runs (block enter) X (after X enter) 6 := straight _ _
  obtain ⟨Y,r,pr⟩ := iterate (i:=16) (j:=12) (n:=n/2) (k:=6) (body:=block stride)
    (fun t Y => Scan X Y p t) (beginScan ptr lo)
    (by
      intro t lt Z q
      refine ⟨?_,_,straight Z stride,q.stride lo⟩
      rw [q.fast,q.keep 12 (by decide) (by decide) (by decide) (by omega),last]
      omega)
    (by
      intro Z q
      rw [q.fast,q.keep 12 (by decide) (by decide) (by decide) (by omega),last]
      omega)
  exact ⟨Y,(e.seq r).mono (by omega),pr⟩

structure Setup (X Y : Tape F) : Prop where
  keep : ∀j, j≠17 → j≠18 → j≠21 → j≠22 → j≠23 → Y.ix j=X.ix j
  mem : Y.mem=X.mem
  fst : Y.ix 17=X.ix (X.ix 15)
  snd : Y.ix 18=X.ix (X.ix 15+1)
  next : Y.ix 21=X.ix 15+2
  yes : Y.ix 22=X.ix 8+3
  no : Y.ix 23=X.ix 8+4

theorem setup (low : 27≤X.ix 15) : Setup X (after X prep) := by
  constructor
  · intro j a b c d e
    simp [prep,after,act,setI,ParityMachine.put,a,b,c,d,e]
  all_goals simp [prep,after,act,setI,ParityMachine.put] <;> grind

theorem append (X : Tape F) (as bs : List Atom) :
    after X (as++bs) = after (after X as) bs := by
  induction as generalizing X with
  | nil => rfl
  | cons a as ih => exact ih (act X a)

structure Emitted (X Y : Tape F) (src : List Nat) : Prop where
  keep : ∀j, j≠8 → (j<X.ix 8 ∨ X.ix 8+src.length≤j) → Y.ix j=X.ix j
  mem : Y.mem=X.mem
  free : Y.ix 8=X.ix 8+src.length
  data : ∀i j, src[i]?=some j → Y.ix (X.ix 8+i)=X.ix j

theorem emitted (lo : 27≤X.ix 8) {src : List Nat} (ids : ∀j∈src, j≠8 ∧ j<27) :
    Emitted X (after X (emit src)) src := by
  induction src generalizing X with
  | nil => exact ⟨fun _ _ _=>rfl,rfl,rfl,by simp⟩
  | cons a as ih =>
    let Y := after X [.save 8 a,.inc 8]
    have ptr : Y.ix 8=X.ix 8+1 := by
      simp [Y,after,act,setI,ParityMachine.put,show 8≠X.ix 8 by omega]
    have high : Y.ix (X.ix 8)=X.ix a := by
      simp [Y,after,act,setI,ParityMachine.put,show X.ix 8≠8 by omega]
    have keep (j : Nat) (e : j≠8) (f : j≠X.ix 8) : Y.ix j=X.ix j := by
      simp [Y,after,act,setI,ParityMachine.put,e,f]
    have q := ih (X:=Y) (by omega) (fun j m=>ids j (List.mem_cons_of_mem _ m))
    change Emitted X (after Y (emit as)) (a::as)
    refine ⟨?_,q.mem,?_,?_⟩
    · intro j e f
      rw [List.length_cons] at f
      exact (q.keep _ e (by omega)).trans (keep j e (by omega))
    · rw [q.free,List.length_cons,ptr];omega
    intro i j e
    cases i with
    | zero =>
      have : a=j := Option.some.inj e
      subst j
      exact (q.keep _ (by omega) (by omega)).trans high
    | succ i =>
      have r : as[i]?=some j := e
      obtain ⟨nj,lj⟩ := ids _ (List.mem_cons_of_mem _ (List.mem_iff_getElem?.mpr ⟨i,r⟩))
      rw [show X.ix 8+i.succ=Y.ix 8+i by omega]
      exact (q.data i _ r).trans (keep j nj (by omega))

structure Born (X Y : Tape F) : Prop where
  keep : ∀j, j≠8 → j≠7 → j≠11 → j≠24 → (j<X.ix 8 ∨ X.ix 8+13≤j) → Y.ix j = X.ix j
  mem : Y.mem=X.mem
  top : Y.ix 7=X.ix 8+9
  free : Y.ix 8=X.ix 8+13
  endAt : Y.ix 11=Y.ix 12
  flag : Y.ix (X.ix 8)=X.ix 20
  fst : Y.ix (X.ix 8+1)=X.ix 17
  snd : Y.ix (X.ix 8+2)=X.ix 18
  right : Job Y (X.ix 8+5) (X.ix 21) (X.ix 12) (X.ix 22) (X.ix 7)
  left : Job Y (X.ix 8+9) (X.ix 11) (X.ix 15) (X.ix 23) (X.ix 8+5)

theorem combine {A B C D E F' : Tape F} (lo : 27≤X.ix 8)
    (au : Emitted X A [20,17,18,19,19]) (bb : B=after A [.mov 24 8])
    (cu : Emitted B C [21,12,22,7]) (dd : D=after C [.mov 7 8])
    (eu : Emitted D E [11,15,23,24]) (ff : F'=after E [.mov 11 12]) :
    Born X F' := by
  have pa : A.ix 8=X.ix 8+5 := au.free
  have pb : B.ix 8=X.ix 8+5 := by rw [bb];exact pa
  have pc : C.ix 8=X.ix 8+9 := by rw [cu.free,pb];rfl
  have pd : D.ix 8=X.ix 8+9 := by rw [dd];exact pc
  have pe : E.ix 8=X.ix 8+13 := by rw [eu.free,pd];rfl
  have a (j : Nat) (n : j≠8) (p : j<X.ix 8 ∨ X.ix 8+5≤j) : A.ix j=X.ix j := au.keep _ n p
  have b (j : Nat) (n : j≠24) : B.ix j=A.ix j := by rw [bb];exact ite_eq_right n
  have c (j : Nat) (n : j≠8) (p : j<X.ix 8+5 ∨ X.ix 8+9≤j) : C.ix j=B.ix j :=
    cu.keep _ n (by rw [pb];exact p)
  have d (j : Nat) (n : j≠7) : D.ix j=C.ix j := by rw [dd];exact ite_eq_right n
  have e (j : Nat) (n : j≠8) (p : j<X.ix 8+9 ∨ X.ix 8+13≤j) : E.ix j=D.ix j :=
    eu.keep _ n (by rw [pd];exact p)
  have f (j : Nat) (n : j≠11) : F'.ix j=E.ix j := by rw [ff];exact ite_eq_right n
  have carry (j : Nat) (low : 27≤j) (hi : j<X.ix 8+5) : F'.ix j=A.ix j := by
    rw [f _ (by omega),e _ (by omega) (by omega),d _ (by omega),
      c _ (by omega) (by omega),b _ (by omega)]
  have rp (i j : Nat) (key : [21,12,22,7][i]?=some j) :
      F'.ix (X.ix 8+5+i)=X.ix j := by
    have := (List.getElem?_eq_some_iff.mp key).1
    simp only [List.length_cons,List.length_nil] at this
    have lim : j≠8 ∧ j≠24 ∧ j<27 := by
      have := List.mem_iff_getElem?.mpr ⟨i,key⟩
      simp at this;omega
    rw [f _ (by omega),e _ (by omega) (by omega),d _ (by omega),←pb,cu.data i _ key,
      b _ (by omega),a _ (by omega) (by omega)]
  have lp (i j : Nat) (key : [11,15,23,24][i]?=some j) :
      F'.ix (X.ix 8+9+i)=B.ix j := by
    have lim : j≠8 ∧ j≠7 ∧ j<27 := by
      have := List.mem_iff_getElem?.mpr ⟨i,key⟩
      simp at this;omega
    rw [f _ (by omega),←pd,eu.data i _ key,d _ (by omega),c _ (by omega) (by omega)]
  refine ⟨?_,?_,?_,by rw [ff];exact pe,by rw [ff];rfl,?_,?_,?_,
    ⟨rp 0 21 rfl,rp 1 12 rfl,rp 2 22 rfl,rp 3 7 rfl⟩,⟨?_,?_,?_,?_⟩⟩
  · intro j u v w x y
    rw [f _ w,e _ u (by omega),d _ v,c _ u (by omega),b _ x,a _ u (by omega)]
  · rw [ff];exact eu.mem.trans (by rw [dd];exact cu.mem.trans (by rw [bb];exact au.mem))
  · rw [f _ (by decide),e _ (by decide) (by omega),dd];exact pc
  · exact (carry _ lo (by omega)).trans (au.data 0 20 rfl)
  · exact (carry _ (by omega) (by omega)).trans (au.data 1 17 rfl)
  · exact (carry _ (by omega) (by omega)).trans (au.data 2 18 rfl)
  · exact (lp 0 11 rfl).trans ((b 11 (by decide)).trans (a 11 (by decide) (by omega)))
  · exact (lp 1 15 rfl).trans ((b 15 (by decide)).trans (a 15 (by decide) (by omega)))
  · exact (lp 2 23 rfl).trans ((b 23 (by decide)).trans (a 23 (by decide) (by omega)))
  exact (lp 3 24 rfl).trans (by rw [bb];exact pa)

theorem group (lo : 27≤X.ix 8) {src : List Nat} (ids : ∀j∈src, j≠8 ∧ j<27) :
    ∃Y, Runs (block (emit src)) X Y (emit src).length ∧ Emitted X Y src :=
  ⟨_,straight X _,emitted lo ids⟩

theorem born (lo : 27≤X.ix 8) : ∃Y, Runs spawn X Y 29 ∧ Born X Y := by
  obtain ⟨A,na,au⟩ := group (src:=[20,17,18,19,19]) lo (by simp)
  let B:=after A [.mov 24 8]
  have nb : Runs (block [.mov 24 8]) A B 1 := straight _ _
  have pb : B.ix 8=X.ix 8+5 := au.free
  obtain ⟨C,nc,cu⟩ := group (src:=[21,12,22,7]) (X:=B) (by omega) (by simp)
  let D:=after C [.mov 7 8]
  have nd : Runs (block [.mov 7 8]) C D 1 := straight _ _
  have pd : D.ix 8=B.ix 8+4 := cu.free
  obtain ⟨E,ne,eu⟩ := group (src:=[11,15,23,24]) (X:=D) (by omega) (by simp)
  have nf : Runs (block [.mov 11 12]) E (after E [.mov 11 12]) 1 := straight _ _
  exact ⟨_,na.seq (nb.seq (nc.seq (nd.seq (ne.seq nf)))),combine lo au rfl cu rfl eu rfl⟩

#print axioms arrive
#print axioms median
#print axioms born
end WordRAM.Native.Consult.Build
