import StencilRankWrite

/-! The append operation is independent of the table and of all
runtime sizes.  The advertised factor price N*w covers both the
vertical stride of the left argument and seeking the right-hand row. -/
namespace StencilRankAppend
open Lean.Grind RollCode ParityMachine StencilRankSeek StencilRankWrite
open FiveStore (Vec)

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F} {u v : Vec F}
  {N w k i : Nat}

def cmd := (StencilRankSeek.cmd ;;ₛ .loop 14 1 StencilRankWrite.body) ;;ₛ
  .atom (.mov 4 1) ;;ₛ .atom (.inc 9)

def cost (N w k : Nat) := (StencilRankSeek.cost N k+(N*(rowFee w+2)+1))+(1+1)

theorem step (s : Safe x u v N w k) (hi : i<N) (p : State x y u v N w k i) :
    ∃ z, Runs StencilRankWrite.body y z (rowFee w) ∧ State x z u v N w k (i+1) := by
  obtain ⟨lo,l,r,t⟩ := target s hi p
  have src := (s.right i hi).1
  rw [←p.srcV] at src
  obtain ⟨g,e,a⟩ := write p.zero lo (by omega) src.1 (by have := src.2;have := p.dstU;omega)
  obtain ⟨old,left,right⟩ := values s hi p a
  have dim : g.ix 5=w := by rw [a.index,p.fixed 5 (by unfold Free;omega),s.width]
  obtain ⟨z,f,keep,fixed,pu,pv,pa,pb,cnt⟩ := walk w dim
  obtain ⟨j,r1,h1⟩ := e
  obtain ⟨j',r2,h2⟩ := f
  cases r2 with
  | seq moves tally =>
    refine ⟨z,⟨_,(r1.seq moves).seq tally,by unfold rowFee;omega⟩,
      ?_,by rw [keep];exact a.zero,by rw [keep];exact old,?_,?_,?_,?_,?_,
      by rw [keep];exact left,by rw [keep];exact right⟩
    · intro l hl
      rw [fixed l hl,a.index];exact p.fixed l hl
    · rw [pu,a.index,p.dstU,Nat.succ_mul]
      omega
    · rw [pv,a.index,p.dstV,Nat.add_assoc]
    · rw [pa,a.index,p.srcU,Nat.add_assoc]
    · rw [pb,a.index,p.srcV,Nat.add_assoc]
    · rw [cnt,a.index,p.count]

structure Result (x y : Tape F) (u v : Vec F) (N w k : Nat) : Prop where
  fixed : ∀ i, i<9 ∨ 15≤i → y.ix i=x.ix i
  count : y.ix 9=k+1
  old : ∀ i, Outside x N w i → y.mem i=x.mem i
  left : ∀ i, i<N → ∀ j, j<w → y.mem (x.ix 0+i*w+j)=
    if j=k then u i else x.mem (x.ix 0+i*w+j)
  right : ∀ j, j<w → ∀ i, i<N → y.mem (x.ix 3+j*N+i)=
    if j=k then v i else x.mem (x.ix 3+j*N+i)

theorem run (s : Safe x u v N w k) (rows : x.ix 4=N) :
    ∃ y, Runs cmd x y (cost N w k) ∧ Result x y u v N w k := by
  obtain ⟨z,e,r⟩ := StencilRankSeek.run s.dim s.used
  obtain ⟨y,g,p⟩ := RollLoops.iterate (i:=14) (j:=1) (body:=StencilRankWrite.body)
    (k:=rowFee w) (n:=N) (fun i t => State x t u v N w k i) (start s r)
    (fun _ hi _ st => ⟨by rw [st.count,st.fixed _ (Or.inl (by decide)),s.dim];exact hi,
      step s hi st⟩)
    (fun _ st => by
      rw [st.count,st.fixed _ (Or.inl (by decide)),s.dim]
      exact Nat.le_refl _)
  refine ⟨_,(e.seq g).seq ((Runs.atom _ (.mov 4 1)).seq (Runs.atom _ (.inc 9))),
    ?_,?_,p.old,?_,?_⟩
  · intro j safe
    by_cases eq : j=4
    · subst j
      exact (p.fixed 1 (Or.inl (by decide))).trans (s.dim.trans rows.symm)
    simp only [act,setI,put,eq,show j≠9 by omega,ite_false]
    exact p.fixed _ (by unfold Free;omega)
  · exact congrArg Nat.succ ((p.fixed 9 (by unfold Free;omega)).trans s.used)
  · intro i hi j hj
    have t := p.left i hi j hj
    simp only [hi,and_true] at t
    exact t
  · intro j hj i hi
    have t := p.right j hj i hi
    simp only [hi,and_true] at t
    exact t

theorem charged (pn : 0<N) (lt : k<w) : cost N w k ≤ 42*(N*w) := by
  have pw : 0<w := by omega
  have one := Nat.mul_pos pn pw
  have u := Nat.le_mul_of_pos_left w pn
  have n := Nat.le_mul_of_pos_right N pw
  have space := Nat.mul_le_mul_left N (Nat.le_of_lt lt)
  unfold cost StencilRankSeek.cost rowFee
  simp only [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,Nat.mul_comm k N] at *
  rw [Nat.mul_assoc 42]
  omega

#print axioms step
#print axioms run
#print axioms charged
end StencilRankAppend
