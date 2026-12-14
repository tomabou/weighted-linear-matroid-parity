import StencilSlice

/-!
Construct the one-sided opposite vector in scratch [fresh,fresh+N).
The query handle in register 20 comes from the retiring label; the
descriptor origin is loaded from the first label, not an advice word.
The row stride skip walks are fully charged in both orientations.
-/
namespace StencilGather
open Lean.Grind StencilCode ParityMachine StencilQuiet StencilRankLayout StencilIndexState
  StencilPort StencilSlice
open RollCode (Tape setI setF)
open FiveStore (Store)
open TensorBlocks (Table)

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {s : Store F} {col : Bool} {d i N w D : Nat} {t : Table}

def seed (t : Table) : List Atom :=
  [.mov 22 2,.set 23 0,.mov 24 20,.mov 25 (header t+8),.mov 26 25]
def bump : List Atom :=
  [.inc 22,.inc 23,.inc 25,.inc 25,.inc 25,.inc 25,.inc 25,.inc 25,.inc 25,.inc 25,.inc 25]
def publish : List Atom := [.mov 7 22,.mov 20 24,.mov 21 26]
def body (col : Bool) := load col ;;ₜ block bump
def endCode := block publish ;;ₜ .part (.atom .zero)
def cmd (t : Table) (col : Bool) :=
  (block (seed t) ;;ₜ .loop 23 1 (body col)) ;;ₜ endCode

def cellCost (w : Nat) := 2+StencilSlice.cost w+11
def fee (N w : Nat) := 5+(N*(cellCost w+2)+1)+4

structure State (x y : Tape F) (s : Store F) (col : Bool) (D d i : Nat) : Prop where
  hold : Hold x y
  output : y.ix 22=x.ix 2+i
  count : y.ix 23=i
  target : y.ix 24=D+d*9
  cursor : y.ix 25=D+i*9
  origin : y.ix 26=D
  done : ∀ k, k<i → y.mem (x.ix 2+k)=vector s d col k

theorem start (col : Bool) (p : Live t s N w x) (q : Indexed t N w D x)
    (key : x.ix 20=D+d*9) :
    ∃ y, Runs (block (seed t)) x y 5 ∧ State x y s col D d 0 := by
  have min := low t
  have hn := Nat.lt_of_lt_of_le p.positive p.narrow
  have first : x.ix (header t+8)=D := by simpa using q.labels.2 0 hn
  refine ⟨_,straight x _,⟨?_,fun _ _ _ => rfl⟩,rfl,rfl,key,?_,?_,
    fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  · intro k h
    unfold Fixed at h
    simp only [seed,after,act,setI,put,show k≠22 by omega,show k≠23 by omega,show k≠24 by omega,
      show k≠25 by omega,show k≠26 by omega,ite_false]
  all_goals
    simp [seed,after,act,setI,put,first,show header t+8≠22 by omega,show header t+8≠23 by omega,
      show header t+8≠24 by omega]

structure Moved (x y : Tape F) : Prop where
  mem : y.mem=x.mem
  fixed : ∀ k, k≠22 → k≠23 → k≠25 → y.ix k=x.ix k
  output : y.ix 22=x.ix 22+1
  count : y.ix 23=x.ix 23+1
  cursor : y.ix 25=x.ix 25+9

theorem move (x : Tape F) :
    ∃ y, Runs (block bump) x y 11 ∧ Moved x y := by
  refine ⟨_,straight x _,rfl,?_,rfl,rfl,rfl⟩
  intro k a b c
  simp only [bump,after,act,setI,put,a,b,c,ite_false]

theorem step (p : Live t s N w x) (q : Indexed t N w D x)
    (room : N≤64*w*w) (hd : d<N) (hi : i<N) (st : State x y s col D d i) :
    ∃ z, Runs (body col) y z (cellCost w) ∧ State x z s col D d (i+1) := by
  have lo := RollRowRoute.floor t
  have free := p.factors.reserve
  have idx := st.output
  obtain ⟨v,f,r⟩ := harvest col (st.hold.live p) (st.hold.indexed p q) room hd hi
    st.target st.cursor (by omega)
  obtain ⟨z,g,m⟩ := move v
  refine ⟨z,f.seq g,⟨?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · intro k h
    unfold Fixed at h
    rw [m.fixed _ (by omega) (by omega) (by omega),r.fixed _ (by omega),st.hold.fixed _ h]
  · intro k l u
    rw [m.mem,r.stable _ (by omega) (by omega),st.hold.mem _ l u]
  · rw [m.output,r.fixed 22 (by omega),st.output,Nat.add_assoc]
  · rw [m.count,r.fixed 23 (by omega),st.count]
  · rw [m.fixed 24 (by decide) (by decide) (by decide),r.fixed 24 (by omega),st.target]
  · rw [m.cursor,r.fixed 25 (by omega),st.cursor];omega
  · rw [m.fixed 26 (by decide) (by decide) (by decide),r.fixed 26 (by omega),st.origin]
  intro k hk
  rw [m.mem]
  by_cases eq : k=i
  · subst k;rw [←idx,r.value]
  rw [r.stable _ (by omega) (by omega),st.done _ (by omega)]

structure Result (x y : Tape F) (s : Store F) (col : Bool) (D d N : Nat) : Prop where
  hold : Hold x y
  zero : y.mem 0=0
  output : y.ix 7=x.ix 2+N
  target : y.ix 20=D+d*9
  origin : y.ix 21=D
  done : ∀ k, k<N → y.mem (x.ix 2+k)=vector s d col k

theorem finish (lo : 0<x.ix 2) (st : State x y s col D d N) :
    ∃ z, Runs endCode y z 4 ∧ Result x z s col D d N := by
  refine ⟨_,(straight y publish).seq (part (RollCode.Runs.atom _ .zero)),⟨?_,?_⟩,?_,
    st.output,st.target,st.origin,?_⟩
  · intro k h
    unfold Fixed at h
    simp only [RollCode.act,publish,after,act,setI,setF,put,show k≠7 by omega,
      show k≠20 by omega,show k≠21 by omega,ite_false,st.hold.fixed _ h]
  · intro k l u
    simp only [RollCode.act,publish,after,act,setI,setF,put,show k≠0 by omega,
      ite_false,st.hold.mem _ l u]
  · simp only [RollCode.act,publish,after,act,setI,setF,put,ite_true];grind
  intro k hk
  simp only [RollCode.act,publish,after,act,setI,setF,put,show x.ix 2+k≠0 by omega,
    ite_false,st.done _ hk]

theorem run (col : Bool) (p : Live t s N w x) (q : Indexed t N w D x)
    (room : N≤64*w*w) (hd : d<N) (key : x.ix 20=D+d*9) :
    ∃ y, Runs (cmd t col) x y (fee N w) ∧ Result x y s col D d N := by
  have := RollRowRoute.floor t
  have := p.factors.reserve
  have dim {i y} (r : State x y s col D d i) : y.ix 1=N :=
    (r.hold.fixed _ (by unfold Fixed;decide)).trans p.factors.dim
  obtain ⟨a,e,m⟩ := start col p q key
  obtain ⟨b,f,r⟩ := iterate (i:=23) (j:=1) (body:=body col) (k:=cellCost w) (n:=N)
    (fun i z => State x z s col D d i) m
    (fun _ hi _ st => ⟨by rw [st.count,dim st];exact hi,step p q room hd hi st⟩)
    (fun _ st => by rw [st.count,dim st];exact Nat.le_refl _)
  obtain ⟨y,g,l⟩ := finish (by omega) r
  exact ⟨y,(e.seq f).seq g,l⟩

#print axioms step
#print axioms run
end StencilGather
