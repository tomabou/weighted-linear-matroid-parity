import WordFieldTrieBuild
/-! Ordinary-index bootstrap for the signed-to-IX bridge.  The trie is the
implicit binary heap on [1,2N); N need not be a power of two. -/
namespace WordRAM.FieldCPU.Trie.Band
open Lean.Grind StencilCode
open RollCode (Tape setI setF)
open ParityMachine (put)
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7600
set_option linter.unusedSectionVars false
variable {F : Type} [Field F] [DecidableEq F] {X Y Z : Tape F}
  {P N i j r K : Nat}

structure Full (P N K i : Nat) (X Y : Tape F) : Prop where
  keep : ∀r, r≠20→spare r→outside P N r→Y.ix r=X.ix r
  same : Y.mem=X.mem
  high : Y.ix 24=P+2*N
  node : ∀j<N,Y.ix (P+j)=P+2*j
  countLeaf : Y.ix 22=i
  cursor : Y.ix 23=P+N+i
  leaf : ∀j<i,Y.ix (P+N+j)=K+j
  now : Y.ix 20=K+i

def leaf : List Atom := [.save 23 20,.inc 23,.inc 22,.inc 20]
def code := block init ;;ₜ .loop 22 19 (block branch) ;;ₜ block [.set 22 0,.mov 20 17] ;;ₜ .loop 22 19 (block leaf)

theorem leafStep (h : Full P N K i X Y) (lo : 42≤P) (hi : i<N) :
    Full P N K (i+1) X (after Y leaf) := by
  have q:=h.cursor
  have s:=h.high
  have t:=h.countLeaf
  have live:=h.now
  have eq (j : Nat) (ne:j≠20) (v : spare j) :
      (after Y leaf).ix j=if j=P+N+i then K+i else Y.ix j:=by
    simp only [leaf,after,act,setI,ParityMachine.put]
    unfold spare at v;grind
  refine ⟨?_,h.same,?_,?_,?_,?_,?_,?_⟩
  · intro j ne v w
    rw [eq j ne v,ite_eq_right (by unfold outside at w;omega),h.keep j ne v w]
  · simp only [leaf,after,act,setI,ParityMachine.put];grind
  · intro j hj
    rw [eq _ (by omega) (by unfold spare;omega),ite_eq_right (by omega),h.node _ hj]
  · simp only [leaf,after,act,setI,ParityMachine.put];grind
  · simp only [leaf,after,act,setI,ParityMachine.put];grind
  case refine_7 => simp only [leaf,after,act,setI,ParityMachine.put];grind
  intro j hj
  rw [eq _ (by omega) (by unfold spare;omega)]
  by_cases e : j=i
  · subst j;simp
  rw [ite_eq_right (by omega)]
  exact h.leaf j (by omega)

theorem build (lo : 42≤P) (size : X.ix 19=N) (base : X.ix 25=P) (origin:X.ix 17=K) :
    ∃Y,Runs code X Y (13*N+7) ∧ Full P N K N X Y := by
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
  have root : Full P N K 0 X (after Z [.set 22 0,.mov 20 17]) := by
    refine ⟨?_,h.same,h.high,?_,rfl,?_,by simp,?_⟩
    · intro j ne v w
      simp only [after,act,setI,ParityMachine.put,ite_eq_right ne,ite_eq_right (show j≠22 by unfold spare at v;omega)]
      exact h.keep _ v w
    · intro j hj
      simp only [after,act,setI,ParityMachine.put,ite_eq_right (show P+j≠22 by omega),ite_eq_right (show P+j≠20 by omega)]
      exact h.node j hj
    · exact h.low
    exact (h.keep _ (by unfold spare;decide) (by unfold outside;omega)).trans origin
  obtain ⟨Y,ev',f⟩:=iterate (i:=22) (j:=19) (body:=block leaf) (n:=N) (k:=4)
    (fun i Y=>Full P N K i X Y) root (by
      intro i hi Y h
      refine ⟨?_,_,straight Y _,leafStep h lo hi⟩
      rw [h.countLeaf,h.keep _ (by decide) (by unfold spare;decide) (by unfold outside;omega),size];exact hi) (by
      intro Y h;rw [h.countLeaf,h.keep _ (by decide) (by unfold spare;decide) (by unfold outside;omega),size];exact Nat.le_refl _)
  exact ⟨_,((straight X init).seq (ev.seq ((straight Z [.set 22 0,.mov 20 17]).seq ev'))).mono
    (by simp only [init,List.length_cons,List.length_nil];omega),f⟩

#print axioms build
end WordRAM.FieldCPU.Trie.Band
