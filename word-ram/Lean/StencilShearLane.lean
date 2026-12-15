import StencilShearScalar

/-! Streaming row axpy or vertical axpy.  Each vertical step uses a
prepaid aligned index link.  The state keeps the untouched part of the
input, so reads of the source stream are valid in every iteration. -/
namespace StencilShearLane
open Lean.Grind StencilCode ParityMachine
open RollCode (Tape setI setF)

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F} {col : Bool}
  {S T : Nat → Nat} {w i j : Nat}

def next (col : Bool) (x : Tape F) (k : Nat) := if col then x.ix k else k+1
def avoid (T : Nat → Nat) (w k : Nat) := ∀ i, i<w → k≠T i
def fixed (k : Nat) := k≠11 ∧ k≠12 ∧ k≠13

structure Input (col : Bool) (S T : Nat → Nat) (w : Nat) (x : Tape F) : Prop where
  width : x.ix 5=w
  alpha : x.ix 10=2
  source : x.ix 11=S 0
  target : x.ix 12=T 0
  count : x.ix 13=0
  lowS : ∀ i, i<w → 22≤S i
  lowT : ∀ i, i<w → 22≤T i
  walkS : ∀ i, i<w → next col x (S i)=S (i+1)
  walkT : ∀ i, i<w → next col x (T i)=T (i+1)
  own : ∀ i, i<w → avoid T w (S i)
  inj : ∀ i, i<w → ∀ j, j<w → T i=T j → i=j

def lap (col : Bool) : List Atom :=
  [.mul 10 11,.store 12 12,if col then .get 11 11 else .inc 11,
    if col then .get 12 12 else .inc 12,.inc 13]

structure Effect (col : Bool) (x y : Tape F) : Prop where
  fixed : ∀ k, StencilShearLane.fixed k → y.ix k=x.ix k
  source : y.ix 11=next col x (x.ix 11)
  target : y.ix 12=next col x (x.ix 12)
  count : y.ix 13=x.ix 13+1
  stable : ∀ k, 0<k → k≠x.ix 12 → y.mem k=x.mem k
  changed : y.mem (x.ix 12)=x.mem (x.ix 12)+x.mem 2*x.mem (x.ix 11)

theorem cell (col : Bool) (p : x.ix 10=2) (lo : 22≤x.ix 12) :
    ∃ y, Runs (block (lap col)) x y 5 ∧ Effect col x y := by
  refine ⟨_,straight x (lap col),?_,?_,?_,?_,?_,?_⟩
  · intro k h
    cases col <;> simp [lap,after,act,setI,setF,put,h.1,h.2.1,h.2.2]
  · cases col <;> rfl
  · cases col <;> simp [lap,after,act,setI,setF,put,next,show x.ix 12≠11 by omega]
  · cases col <;> rfl
  · intro k pos ne
    cases col <;> simp [lap,after,act,setI,setF,put,ne,show k≠0 by omega]
  cases col <;> simp [lap,after,act,setI,setF,put,p,show x.ix 12≠0 by omega,Semiring.add_comm]

structure State (S T : Nat → Nat) (x y : Tape F) (i : Nat) : Prop where
  fixed : ∀ k, StencilShearLane.fixed k → y.ix k=x.ix k
  source : y.ix 11=S i
  target : y.ix 12=T i
  count : y.ix 13=i
  stable : ∀ k, 0<k → avoid T i k → y.mem k=x.mem k
  done : ∀ k, k<i → y.mem (T k)=x.mem (T k)+x.mem 2*x.mem (S k)

theorem step (p : Input col S T w x) (r : State S T x y i) (hi : i<w) :
    ∃ z, Runs (block (lap col)) y z 5 ∧ State S T x z (i+1) := by
  have a := p.lowS i hi
  have b := p.lowT i hi
  have sh := r.source
  have th := r.target
  obtain ⟨z,g,m⟩ := cell col ((r.fixed _ (by unfold fixed;decide)).trans p.alpha) (by omega)
  refine ⟨z,g,fun _ h => (m.fixed _ h).trans (r.fixed _ h),?_,?_,by rw [m.count,r.count],?_,?_⟩
  · rw [m.source,sh,←p.walkS i hi]
    unfold next
    rw [r.fixed _ (by unfold fixed;omega)]
  · rw [m.target,th,←p.walkT i hi]
    unfold next
    rw [r.fixed _ (by unfold fixed;omega)]
  · intro k lo ok
    rw [m.stable _ lo (by rw [th];exact ok i (by omega)),r.stable _ lo (fun _ _ => ok _ (by omega))]
  intro k hk
  by_cases eq : k=i
  · subst k
    have flag : avoid T i 2 := fun j hj => by have := p.lowT j (by omega);omega
    have safe : avoid T i (T i) := fun j hj h => by have := p.inj i hi j (by omega) h;omega
    have src : avoid T i (S i) := fun j hj => p.own i hi j (by omega)
    have val := m.changed
    rw [sh,th,r.stable _ (by omega) safe,r.stable _ (by decide) flag,
      r.stable _ (by omega) src] at val
    exact val
  have lo := p.lowT k (by omega)
  have ne : T k≠T i := fun h => eq (p.inj _ (by omega) _ hi h)
  rw [m.stable _ (by omega) (by omega),r.done _ (by omega)]

def cmd (col : Bool) := Cmd.loop 13 5 (block (lap col))
def fee (w : Nat) := w*(5+2)+1

theorem run (p : Input col S T w x) :
    ∃ y, Runs (cmd col) x y (fee w) ∧ State S T x y w := by
  have start : State S T x x 0 :=
    ⟨fun _ _ => rfl,p.source,p.target,p.count,fun _ _ _ => rfl,
      fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  have bound {i y} (r : State S T x y i) : y.ix 5=w :=
    (r.fixed _ (by unfold fixed;decide)).trans p.width
  exact iterate (i:=13) (j:=5) (body:=block (lap col)) (k:=5) (n:=w)
    (fun i y => State S T x y i) start
    (fun _ hi _ st => ⟨by rw [st.count,bound st];exact hi,step p st hi⟩)
    (fun _ st => by rw [st.count,bound st];exact Nat.le_refl _)

#print axioms cell
#print axioms step
#print axioms run
end StencilShearLane
