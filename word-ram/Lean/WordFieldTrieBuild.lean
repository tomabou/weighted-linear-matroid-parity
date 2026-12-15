import WordGaugeHeader
/-! Ordinary-index bootstrap for the signed-to-IX bridge.  The trie is the
implicit binary heap on [1,2N); N need not be a power of two. -/
namespace WordRAM.FieldCPU.Trie
open Lean.Grind StencilCode
open RollCode (Tape setI setF)
open ParityMachine (put)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7600
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [DecidableEq F] {X Y Z : Tape F}
  {P N i j r : Nat}

def spare (r : Nat) := r<22 ∨ 24<r
def outside (P N r : Nat) := r<P ∨ P+2*N≤r

structure Mark (P N i : Nat) (X Y : Tape F) : Prop where
  keep : ∀r, spare r→outside P N r→Y.ix r=X.ix r
  same : Y.mem=X.mem
  cnt : Y.ix 22=i
  low : Y.ix 23=P+i
  high : Y.ix 24=P+2*i
  node : ∀j<i,Y.ix (P+j)=P+2*j

structure Full (P N i : Nat) (X Y : Tape F) : Prop where
  keep : ∀r, spare r→outside P N r→Y.ix r=X.ix r
  same : Y.mem=X.mem
  high : Y.ix 24=P+2*N
  node : ∀j<N,Y.ix (P+j)=P+2*j
  countLeaf : Y.ix 22=i
  cursor : Y.ix 23=P+N+i
  leaf : ∀j<i,Y.ix (P+N+j)=j

def branch : List Atom := [.save 23 24,.inc 23,.inc 24,.inc 24,.inc 22]
def leaf : List Atom := [.save 23 22,.inc 23,.inc 22]
def init : List Atom := [.set 22 0,.mov 23 25,.mov 24 25]
def code := block init ;;ₜ .loop 22 19 (block branch) ;;ₜ block [.set 22 0] ;;ₜ .loop 22 19 (block leaf)

theorem nodeStep (h : Mark P N i X Y) (lo : 42≤P) (hi : i<N) :
    Mark P N (i+1) X (after Y branch) := by
  have q:=h.low
  have s:=h.high
  have t:=h.cnt
  have eq (j : Nat) (v : spare j) :
      (after Y branch).ix j=if j=P+i then P+2*i else Y.ix j:=by
    simp only [branch,after,act,setI,ParityMachine.put]
    unfold spare at v;grind
  refine ⟨?_,h.same,?_,?_,?_,?_⟩
  · intro j v w
    rw [eq j v,ite_eq_right (by unfold outside at w;omega),h.keep j v w]
  · simp only [branch,after,act,setI,ParityMachine.put];grind
  · simp only [branch,after,act,setI,ParityMachine.put];grind
  · simp only [branch,after,act,setI,ParityMachine.put];grind
  intro j hj
  rw [eq _ (by unfold spare;omega)]
  by_cases e : j=i
  · subst j;simp
  rw [ite_eq_right (by omega)]
  exact h.node j (by omega)

theorem leafStep (h : Full P N i X Y) (lo : 42≤P) (hi : i<N) :
    Full P N (i+1) X (after Y leaf) := by
  have q:=h.cursor
  have s:=h.high
  have t:=h.countLeaf
  have eq (j : Nat) (v : spare j) :
      (after Y leaf).ix j=if j=P+N+i then i else Y.ix j:=by
    simp only [leaf,after,act,setI,ParityMachine.put]
    unfold spare at v;grind
  refine ⟨?_,h.same,?_,?_,?_,?_,?_⟩
  · intro j v w
    rw [eq j v,ite_eq_right (by unfold outside at w;omega),h.keep j v w]
  · simp only [leaf,after,act,setI,ParityMachine.put];grind
  · intro j hj
    rw [eq _ (by unfold spare;omega),ite_eq_right (by omega),h.node _ hj]
  · simp only [leaf,after,act,setI,ParityMachine.put];grind
  · simp only [leaf,after,act,setI,ParityMachine.put];grind
  intro j hj
  rw [eq _ (by unfold spare;omega)]
  by_cases e : j=i
  · subst j;simp
  rw [ite_eq_right (by omega)]
  exact h.leaf j (by omega)

theorem build (lo : 42≤P) (size : X.ix 19=N) (base : X.ix 25=P) :
    ∃Y,Runs code X Y (12*N+6) ∧ Full P N N X Y := by
  have seed : Mark P N 0 X (after X init) := by
    refine ⟨?_,rfl,rfl,?_,?_,fun _ m=>by omega⟩
    · intro j h _
      simp only [init,after,act,setI,ParityMachine.put];unfold spare at h;grind
    · exact base
    · exact base
  obtain ⟨Z,ev,h⟩:=iterate (i:=22) (j:=19) (body:=block branch) (n:=N) (k:=5)
    (fun i Y=>Mark P N i X Y) seed (by
      intro i hi Y h
      refine ⟨?_,_,straight Y _,nodeStep h lo hi⟩
      rw [h.cnt,h.keep _ (by unfold spare;decide) (by unfold outside;omega),size];exact hi) (by
      intro Y h;rw [h.cnt,h.keep _ (by unfold spare;decide) (by unfold outside;omega),size];exact Nat.le_refl _)
  have root : Full P N 0 X (after Z [.set 22 0]) := by
    refine ⟨?_,h.same,h.high,?_,rfl,h.low,by simp⟩
    · intro j v w
      simp only [after,act,setI,ParityMachine.put,ite_eq_right (show j≠22 by unfold spare at v;omega)]
      exact h.keep _ v w
    intro j hj
    simp only [after,act,setI,ParityMachine.put,ite_eq_right (show P+j≠22 by omega)]
    exact h.node j hj
  obtain ⟨Y,ev',f⟩:=iterate (i:=22) (j:=19) (body:=block leaf) (n:=N) (k:=3)
    (fun i Y=>Full P N i X Y) root (by
      intro i hi Y h
      refine ⟨?_,_,straight Y _,leafStep h lo hi⟩
      rw [h.countLeaf,h.keep _ (by unfold spare;decide) (by unfold outside;omega),size];exact hi) (by
      intro Y h;rw [h.countLeaf,h.keep _ (by unfold spare;decide) (by unfold outside;omega),size];exact Nat.le_refl _)
  exact ⟨_,((straight X init).seq (ev.seq ((straight Z [.set 22 0]).seq ev'))).mono
    (by simp only [init,List.length_cons,List.length_nil];omega),f⟩

#print axioms build
end WordRAM.FieldCPU.Trie
