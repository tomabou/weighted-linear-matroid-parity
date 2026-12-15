import WordThreadJobs

/-! Recursive reconstruction of the charged LIFO traversal. -/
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


def Values (X : Tape F) (l m : Nat) (xs : List Cell) :=
  ∀i z, xs[i]?=some z → X.ix (l+2*i)=z.1 ∧ X.ix (l+2*i+1)=z.2 ∧ z.1<m ∧ z.2<m

def Own (X : Tape F) (n j : Nat) :=
  (X.ix 8≤j ∧ j<X.ix 8+13*n) ∨ (X.ix 10≤j ∧ j≤X.ix 10+n)

structure Finished (X Y : Tape F) (b f base off m p q d : Nat) (xs : List Cell) : Prop where
  keep : ∀j, quiet j → j≠p → ¬Own X xs.length j → Y.ix j=X.ix j
  mem : Y.mem=X.mem
  top : Y.ix 7=q
  free : Y.ix 8=X.ix 8+13*xs.length
  leaf : Y.ix 10=X.ix 10+xs.length+1
  zero : Y.ix 19=0
  unit : Y.ix 20=1
  tree : ∀ρ : State b f,
    (∀j, Own X xs.length j → Probe.index ρ j=Y.ix j) →
    Wired ρ base m (Y.ix p) (grow d off xs)

def fee (d n : Nat) := 14+90*n+8*d*n

theorem nil (h : Ready X l 0 p q) (addr : X.ix 10=base+off)
    (cap : Small b (X.ix 10)) :
    ∃Y, chunk X Y (fee d 0) ∧ Finished X Y b f base off m p q d [] := by
  obtain ⟨Y,r,a⟩ := leaf h
  have low := h.lo
  have sep := h.before
  have room := h.room
  refine ⟨Y,r,?_,a.mem,a.stack,a.free,a.leaf,a.zero,a.unit,?_⟩
  · intro j z v g
    simp only [Own,List.length_nil] at g
    exact a.keep _ z v (by omega)
  intro ρ use
  have eq : grow d off []=.leaf off := by cases d <;> rfl
  rw [eq,a.target,addr]
  rw [addr] at cap
  refine .stop (by omega) cap ?_
  rw [←addr,use _ (by simp [Own]),a.terminal]

theorem account {x y : Nat} (sum : x+y+1=n) :
    8*(n/2)+63+fee d x+fee d y ≤ fee (d+1) n := by
  subst n
  simp only [fee,Nat.mul_add,Nat.add_mul,Nat.mul_one]
  omega

theorem branchReady (h : Ready X l n p q) (a : Branch X Y l n p q)
    (pos : 0<n) :
    Ready Y l (n/2) (X.ix 8+4) (X.ix 8+5) := by
  have ⟨_,_,lo,sep,room,apart,_,_⟩ := h
  have := a.top
  have := a.free
  have := a.leaf
  exact ⟨by rw [a.top];exact a.left,by omega,by omega,by omega,by omega,by omega,a.zero,a.unit⟩

theorem resume (h : Ready X l n p q) (a : Branch X Y l n p q)
    (piece : Finished Y Z b f base off m (X.ix 8+4) (X.ix 8+5) d xs)
    (eq : xs.length=n/2) (sum : xs.length+t+1=n) :
    Ready Z (l+2*(n/2)+2) t (X.ix 8+3) q := by
  have ⟨_,_,lo,sep,room,apart,_,_⟩ := h
  have := a.free
  have := a.leaf
  have := piece.top
  have := piece.free
  have := piece.leaf
  refine ⟨?_,by omega,by omega,by omega,by omega,by omega,piece.zero,piece.unit⟩
  rw [piece.top,show l+2*(n/2)+2+2*t=l+2*n by omega]
  have same (i : Nat) (lt : i≤3) : Z.ix (X.ix 8+5+i)=Y.ix (X.ix 8+5+i) :=
    piece.keep _ (by unfold quiet;omega) (by omega) (by unfold Own;omega)
  exact ⟨(same 0 (by decide)).trans a.right.first,(same 1 (by decide)).trans a.right.last,
    (same 2 (by decide)).trans a.right.ptr,(same 3 (by decide)).trans a.right.tail⟩

theorem tie {whole : List Cell} {z : Cell}
    (h : Ready X l whole.length p q) (a : Branch X Y l whole.length p q)
    (lt : Finished Y Z b f base off m (X.ix 8+4) (X.ix 8+5) d xs)
    (rt : Finished Z W b f base (off+xs.length+1) m (X.ix 8+3) q d ys)
    (eq : xs.length=whole.length/2) (sum : xs.length+ys.length+1=whole.length)
    (shape : grow (d+1) off whole=.fork z.1 z.2 (grow d (off+xs.length+1) ys) (grow d off xs))
    (values : X.ix (l+2*xs.length)=z.1 ∧ X.ix (l+2*xs.length+1)=z.2 ∧ z.1<m ∧ z.2<m)
    (cap : Small b (X.ix 10+whole.length)) :
    Finished X W b f base off m p q (d+1) whole := by
  have ⟨_,_,lo,sep,room,apart,_,_⟩ := h
  have := a.free
  have := a.leaf
  have := lt.free
  have := lt.leaf
  have := rt.free
  have := rt.leaf
  refine ⟨?_,rt.mem.trans (lt.mem.trans a.mem),rt.top,by omega,by omega,rt.zero,rt.unit,?_⟩
  · intro i quiet' ne outside
    unfold Own at outside
    rw [rt.keep _ quiet' (by omega) (by unfold Own;omega),
      lt.keep _ quiet' (by omega) (by unfold Own;omega),a.keep _ quiet' ne (by omega) (by omega)]
  intro ρ read
  have root : W.ix p=X.ix 8 := by
    rw [rt.keep _ (by unfold quiet;omega) (by omega) (by unfold Own;omega),
      lt.keep _ (by unfold quiet;omega) (by omega) (by unfold Own;omega),a.target]
  have ptr : W.ix (X.ix 8+4)=Z.ix (X.ix 8+4) :=
    rt.keep _ (by unfold quiet;omega) (by omega) (by unfold Own;omega)
  have head (i : Nat) (bound : i≤2) : Probe.index ρ (X.ix 8+i)=Y.ix (X.ix 8+i) := by
    rw [read _ (by unfold Own;omega),rt.keep _ (by unfold quiet;omega)
      (by omega) (by unfold Own;omega),lt.keep _ (by unfold quiet;omega) (by omega) (by unfold Own;omega)]
  rw [shape,root]
  refine .node ?_ values.2.2.1 values.2.2.2
    (rt.tree ρ (fun j inc => read _ (by unfold Own at *;omega))) (lt.tree ρ ?_)
  · refine ⟨by omega,cap.down (by omega),?_,?_,?_,read _ (by unfold Own;omega),
      (read _ (by unfold Own;omega)).trans ptr⟩
    · exact ((head 0 (by decide)).trans a.flag).symm ▸ (by decide : (1:Nat)≠0)
    · rw [head 1 (by decide),a.fst,←eq,values.1]
    rw [head 2 (by decide),a.snd,←eq,values.2.1]
  intro j inc
  unfold Own at inc
  exact (read _ (by unfold Own;omega)).trans
    (rt.keep _ (by unfold quiet;omega) (by omega) (by unfold Own;omega))

theorem traverse (fit : xs.length<2^d) (h : Ready X l xs.length p q)
    (addr : X.ix 10=base+off) (cap : Small b (X.ix 10+xs.length))
    (data : Values X l m xs) :
    ∃W, chunk X W (fee d xs.length) ∧ Finished X W b f base off m p q d xs := by
  induction d generalizing X l off xs p q with
  | zero =>
    have empty : xs=[] := List.length_eq_zero_iff.mp (by rw [Nat.pow_zero] at fit;omega)
    subst xs; exact nil h addr cap
  | succ d ih =>
    cases div : xs.drop (xs.length/2) with
    | nil =>
      have val := congrArg List.length div
      rw [List.length_nil,List.length_drop] at val
      have empty : xs=[] := List.length_eq_zero_iff.mp (by omega)
      subst xs; exact nil h addr cap
    | cons z ys =>
      let ls := xs.take (xs.length/2)
      have eq : ls.length=xs.length/2 := by unfold ls;rw [List.length_take];omega
      have len := congrArg List.length div
      rw [List.length_drop,List.length_cons] at len
      have sum : ls.length+ys.length+1=xs.length := by omega
      have pos : 0<xs.length := by omega
      rw [Nat.pow_succ] at fit
      have middle := data (xs.length/2) z (by
        rw [←Nat.add_zero (xs.length/2),←List.getElem?_drop,div];rfl)
      obtain ⟨Y,r,a⟩ := fork h pos
      have ⟨_,_,lo,sep,room,apart,_,_⟩ := h
      have := a.free
      have := a.leaf
      have far (i : Nat) (hl : l≤i) : Y.ix i=X.ix i :=
        a.keep _ (by unfold quiet;omega) (by omega) (by omega) (by omega)
      have ad : Ready Y l ls.length (X.ix 8+4) (X.ix 8+5) := by
        rw [eq];exact branchReady h a pos
      have src : Values Y l m ls := by
        intro i z e
        have lim := (List.getElem?_eq_some_iff.mp e).1
        unfold ls at e
        rw [List.getElem?_take,ite_eq_left (by omega)] at e
        rw [far _ (by omega),far _ (by omega)]
        exact data i z e
      obtain ⟨Z,s,built⟩ := ih (off:=off) (by omega) ad (by omega) (cap.down (by omega)) src
      have := built.leaf
      have := built.free
      have next := resume h a built eq sum
      have later (i : Nat) (hi : l≤i) : Z.ix i=X.ix i :=
        (built.keep i (by unfold quiet;omega) (by omega) (by unfold Own;omega)).trans (far i hi)
      have tail : Values Z (l+2*(xs.length/2)+2) m ys := by
        intro i z' e
        have lifted : xs[xs.length/2+(i+1)]?=some z' := by
          rw [←List.getElem?_drop,div,List.getElem?_cons_succ];exact e
        rw [show l+2*(xs.length/2)+2+2*i=l+2*(xs.length/2+(i+1)) by omega,
          later _ (by omega),later _ (by omega)]
        exact data _ _ lifted
      obtain ⟨W,t,rest⟩ := ih (off:=off+ls.length+1) (by omega) next
        (by omega) (cap.down (by omega)) tail
      refine ⟨W,?_,tie (z:=z) h a built rest eq sum ?_ ?_ cap⟩
      · intro V j out
        exact (chain (chain r s) t V j out).mono (Nat.add_le_add_right (account sum) j)
      · rw [eq,grow]
        simp only [div]
        rfl
      rw [eq];exact middle

#print axioms traverse
end WordRAM.Native.Consult.Build
