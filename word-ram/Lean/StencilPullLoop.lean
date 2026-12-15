import StencilPull

/-! An entire selector band is swept once on retirement. Inactive,
selected and unrelated slots are all covered by a single invariant.
No assumption of injectivity of sparse selectors is used. -/
namespace StencilPullLoop
open Lean.Grind StencilCode StencilModel StencilPull
open RollCode (Tape)
open FiveStore (Sparse clear takeCoeff)

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {b : Bank} {col : Bool} {d i N : Nat} {m : Sparse F}

def Outside (a N i : Nat) := i<a ∨ a+N≤i

structure Input (b : Bank) (col : Bool) (N d : Nat) (m : Sparse F) (x : Tape F) : Prop where
  dim : x.ix 1=N
  lo : 0<b.weight
  hi : 22≤b.owners
  room : b.weight+N≤b.output
  zero : x.mem 0=0
  weight : ∀ i, i<N → x.mem (b.weight+i)=wt m i
  owners : ∀ i, i<N → x.ix (b.owners+i)=b.encode (src m i)
  high : ∀ i, i<N → b.owners+N≤b.encode (src m i)
  cur : ∀ i, i<N → b.owners+N≤spot b col i
  test : ∀ i, i<N → (probe col x (b.encode (src m i))=b.marker ↔ src m i=d)
  self : ∀ i, i<N → locate col x (spot b col i)=b.encode i

structure State (b : Bank) (col : Bool) (N d i : Nat) (m : Sparse F) (x y : Tape F) : Prop where
  atPos : At b col i y
  zero : y.mem 0=0
  fixed : ∀ k, Base k → Outside b.owners N k → y.ix k=x.ix k
  stable : ∀ k, Outside b.output N k → Outside b.weight N k → y.mem k=x.mem k
  weights : ∀ k, k<N → y.mem (b.weight+k)=if k<i then wt (clear m d) k else wt m k
  owners : ∀ k, k<N → y.ix (b.owners+k)=
    if k<i then b.encode (src (clear m d) k) else b.encode (src m k)
  output : ∀ k, k<i → y.mem (b.output+k)=takeCoeff m d k

omit [DecidableEq F] in
theorem start (s : Input b col N d m x) (p : At b col 0 x) : State b col N d 0 m x x :=
  ⟨p,s.zero,fun _ _ _ => rfl,fun _ _ _ => rfl,fun k h => by simp [s.weight k h],
    fun k h => by simp [s.owners k h],fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

omit [DecidableEq F] in
theorem ready (s : Input b col N d m x) (p : State b col N d i m x y) (hi : i<N) :
    Cell b col i d m y := by
  have lo := s.hi
  have room := s.room
  have sel := s.high i hi
  have cur := s.cur i hi
  have a := p.fixed (b.encode (src m i)) (by unfold Base;omega) (Or.inr sel)
  have c := p.fixed (spot b col i) (by unfold Base;omega) (Or.inr cur)
  refine ⟨s.lo,s.hi,by omega,by omega,by omega,p.zero,by simpa using p.weights i hi,
    by simpa using p.owners i hi,?_,?_⟩
  · unfold probe
    rw [a];exact s.test i hi
  unfold locate
  rw [c];exact s.self i hi

omit [DecidableEq F] in
theorem advance (s : Input b col N d m x) (p : State b col N d i m x y) (hi : i<N)
    (a : At b col (i+1) z) (g : Update b i d m y z) :
    State b col N d (i+1) m x z := by
  have lo := s.hi
  have room := s.room
  refine ⟨a,g.zero,?_,?_,?_,?_,?_⟩
  · intro k h o
    rw [g.fixed _ h (by unfold Outside at o;omega),p.fixed _ h o]
  · intro k l r
    rw [g.stable _ (by unfold Outside at l;omega) (by unfold Outside at r;omega),p.stable _ l r]
  · intro k hk
    by_cases eq : k=i
    · subst k
      rw [g.weight,ite_eq_left (by omega)]
    rw [g.stable _ (by omega) (by omega),p.weights _ hk]
    split <;> split <;> first | rfl | omega
  · intro k hk
    by_cases eq : k=i
    · subst k
      rw [g.owner,ite_eq_left (by omega)]
    rw [g.fixed _ (by unfold Base;omega) (by omega),p.owners _ hk]
    split <;> split <;> first | rfl | omega
  intro k hk
  by_cases eq : k=i
  · subst k; exact g.extracted
  rw [g.stable _ (by omega) (by omega),p.output _ (by omega)]

def cmd (col : Bool) := Cmd.loop 19 1 (body col)
def cost (N : Nat) := N*(37+2)+1

structure Result (b : Bank) (N d : Nat) (m : Sparse F) (x y : Tape F) : Prop where
  fixed : ∀ k, Base k → Outside b.owners N k → y.ix k=x.ix k
  stable : ∀ k, Outside b.output N k → Outside b.weight N k → y.mem k=x.mem k
  weights : ∀ k, k<N → y.mem (b.weight+k)=wt (clear m d) k
  owners : ∀ k, k<N → y.ix (b.owners+k)=b.encode (src (clear m d) k)
  output : ∀ k, k<N → y.mem (b.output+k)=takeCoeff m d k

theorem run (s : Input b col N d m x) (p : At b col 0 x) :
    ∃ y, Runs (cmd col) x y (cost N) ∧ Result b N d m x y := by
  have := s.hi
  have dim {i y} (r : State b col N d i m x y) : y.ix 1=N :=
    (r.fixed _ (by unfold Base;decide) (Or.inl (by omega))).trans s.dim
  obtain ⟨y,e,h⟩ := iterate (i:=19) (j:=1) (body:=body col) (k:=37) (n:=N)
    (fun k z => State b col N d k m x z) (start s p)
    (fun _ hi _ st => by
      obtain ⟨z,g,t,c⟩ := pull st.atPos (ready s st hi)
      exact ⟨by rw [st.atPos.count,dim st];exact hi,z,g,advance s st hi t c⟩)
    (fun _ st => by rw [st.atPos.count,dim st];exact Nat.le_refl _)
  exact ⟨y,e,h.fixed,h.stable,fun _ hk => by rw [h.weights _ hk,ite_eq_left hk],
    fun _ hk => by rw [h.owners _ hk,ite_eq_left hk],h.output⟩

#print axioms advance
#print axioms run
end StencilPullLoop
