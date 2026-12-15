import WordThreadBuild

/-! Charged loop chunks for leaves and internal nodes of the sender tree. -/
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


structure Ready (X : Tape F) (l n p q : Nat) : Prop where
  job : Job X (X.ix 7) l (l+2*n) p q
  high : 27≤X.ix 7
  lo : 27≤p
  before : p<X.ix 8
  room : X.ix 8+13*n≤X.ix 10
  apart : X.ix 10+n<l
  zero : X.ix 19=0
  unit : X.ix 20=1

def chunk (X Y : Tape F) (k : Nat) :=
  ∀ Z j, Runs cmd Y Z j → Runs cmd X Z (k+j)

theorem chain (a : chunk X Y k) (b : chunk Y Z t) : chunk X Z (k+t) := by
  intro W j rest
  rw [Nat.add_assoc]
  exact a _ _ (b _ _ rest)

theorem opened (low : X.ix 19<X.ix 7) (r : Runs action X Y k) :
    chunk X Y (k+2) := by
  rintro Z j ⟨t,rest,u⟩
  obtain ⟨m,e,f⟩ := r
  exact ⟨_,.again low e rest,by omega⟩

theorem leaf (h : Ready X l 0 p q) :
    ∃Y, chunk X Y 14 ∧ Arrive X Y l l p q := by
  have ⟨j,hi,lo,sep,room,_,zero,unit⟩ := h
  obtain ⟨Y,r,a⟩ : ∃Y, Runs (block pop) X Y 11 ∧ Arrive X Y l l p q :=
    ⟨_,straight _ _,arrive j hi lo (by omega) zero unit⟩
  have skip : Runs (.loop 11 12 forkCode) Y Y 1 := ⟨_,.stop (by rw [a.start,a.stop];omega),by omega⟩
  exact ⟨Y,opened (by omega) (r.seq skip),a⟩

structure Branch (X Y : Tape F) (l n p q : Nat) : Prop where
  keep : ∀j, quiet j → j≠p → (j<X.ix 8 ∨ X.ix 8+13≤j) → j≠X.ix 10 → Y.ix j=X.ix j
  mem : Y.mem=X.mem
  top : Y.ix 7=X.ix 8+9
  free : Y.ix 8=X.ix 8+13
  leaf : Y.ix 10=X.ix 10
  zero : Y.ix 19=0
  unit : Y.ix 20=1
  target : Y.ix p=X.ix 8
  flag : Y.ix (X.ix 8)=1
  fst : Y.ix (X.ix 8+1)=X.ix (l+2*(n/2))
  snd : Y.ix (X.ix 8+2)=X.ix (l+2*(n/2)+1)
  left : Job Y (X.ix 8+9) l (l+2*(n/2)) (X.ix 8+4) (X.ix 8+5)
  right : Job Y (X.ix 8+5) (l+2*(n/2)+2) (l+2*n) (X.ix 8+3) q

theorem produce {A B C : Tape F} (h : Ready X l n p q)
    (ar : Arrive X A l (l+2*n) p q) (sc : Scan A B p (n/2))
    (se : Setup B C) (br : Born C Y) : Branch X Y l n p q := by
  have ⟨_,_,lo,sep,room,away,_,_⟩ := h
  have move (i : Nat) (quiet : i≠10 ∧ i≠15 ∧ i≠16 ∧ i≠17 ∧ i≠18 ∧ i≠21 ∧ i≠22 ∧ i≠23 ∧ i≠p) :
      C.ix i=A.ix i := by
    rw [se.keep _ (by omega) (by omega) (by omega) (by omega) (by omega),
      sc.keep _ (by omega) (by omega) (by omega) (by omega)]
  have mid : B.ix 15=l+2*(n/2) := by rw [sc.slow,ar.start]
  have base : B.ix 8=X.ix 8 := by
    rw [sc.keep _ (by decide) (by decide) (by decide) (by omega),ar.free]
  have addr : C.ix 8=X.ix 8 := (move _ (by omega)).trans ar.free
  have frame (i : Nat) (large : 27≤i) (miss : i≠p) (ne : i≠X.ix 10) : B.ix i=X.ix i :=
    (sc.keep _ (by omega) (by omega) (by omega) miss).trans (ar.keep i (.inr (.inr large)) miss ne)
  have fix (i : Nat) (hi : 9<i) (ne : i≠11) (safe : i<24) : Y.ix i=C.ix i :=
    br.keep _ (by omega) (by omega) ne (by omega) (by omega)
  refine ⟨?_,br.mem.trans (se.mem.trans (sc.mem.trans ar.mem)),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj ne gap away
    unfold quiet at hj
    rw [br.keep _ (by omega) (by omega) (by omega) (by omega) (by omega),
      move _ (by omega),ar.keep _ hj ne away]
  · rw [br.top,addr]
  · rw [br.free,addr]
  · rw [fix _ (by decide) (by decide) (by decide),se.keep _ (by decide) (by decide)
      (by decide) (by decide) (by decide),sc.rewind,ar.old]
  · rw [fix _ (by decide) (by decide) (by decide),move _ (by omega),ar.zero]
  · rw [fix _ (by decide) (by decide) (by decide),move _ (by omega),ar.unit]
  · rw [br.keep _ (by omega) (by omega) (by omega) (by omega) (by omega),
      se.keep _ (by omega) (by omega) (by omega) (by omega) (by omega),sc.mark,ar.free]
  · rw [←addr,br.flag,move _ (by omega),ar.unit]
  · rw [←addr,br.fst,se.fst,mid,frame _ (by omega) (by omega) (by omega)]
  · rw [←addr,br.snd,se.snd,mid,frame _ (by omega) (by omega) (by omega)]
  · have j := br.left
    rw [addr,move 11 (by omega),ar.start,se.keep 15 (by decide) (by decide) (by decide)
      (by decide) (by decide),mid,se.no,base] at j
    exact j
  have j := br.right
  rw [addr,se.next,mid,move 12 (by omega),ar.stop,se.yes,base,move 7 (by omega),ar.stack] at j
  exact j

theorem fork (h : Ready X l n p q) (pos : 0<n) :
    ∃Y, chunk X Y (8*(n/2)+63) ∧ Branch X Y l n p q := by
  have ⟨j,hi,lo,sep,room,apart,zero,unit⟩ := h
  obtain ⟨A,r,ar⟩ : ∃A, Runs (block pop) X A 11 ∧ Arrive X A l (l+2*n) p q :=
    ⟨_,straight _ _,arrive j hi lo (by omega) zero unit⟩
  obtain ⟨B,v,sc⟩ := median ar.ptr lo (n:=n) (by rw [ar.stop,ar.start])
  obtain ⟨C,t,se⟩ : ∃C, Runs (block prep) B C 11 ∧ Setup B C :=
    ⟨_,straight _ _,setup (by rw [sc.slow,ar.start];omega)⟩
  have base : C.ix 8=X.ix 8 := by
    rw [se.keep _ (by decide) (by decide) (by decide) (by decide) (by decide),
      sc.keep _ (by decide) (by decide) (by decide) (by omega),ar.free]
  obtain ⟨Y,w,br⟩ := born (X:=C) (by omega)
  obtain ⟨i,ex,cost⟩ : Runs forkCode A Y (8*(n/2)+47) := (v.seq (t.seq w)).mono (by omega)
  have loop : Runs (.loop 11 12 forkCode) A Y (8*(n/2)+50) :=
    ⟨_,.again (by rw [ar.start,ar.stop];omega) ex (.stop (by rw [br.endAt];omega)),by omega⟩
  refine ⟨Y,?_,produce h ar sc se br⟩
  rw [show 8*(n/2)+63=11+(8*(n/2)+50)+2 by omega]
  exact opened (by omega) (r.seq loop)

#print axioms leaf
#print axioms fork
end WordRAM.Native.Consult.Build
