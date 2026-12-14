import StencilCut

/-!
One step of the retirement sweep. The encoded owner is a row address
for a left slot, a cache-cell address for a right slot. The latter's
index link identifies a descriptor. Both compare in constant cost.
-/
namespace StencilPull
open Lean.Grind StencilCode ParityMachine StencilModel
open RollCode (Tape setI)
open FiveStore (Sparse clear takeCoeff)

structure Bank where
  weight : Nat
  owners : Nat
  output : Nat
  cursor : Nat
  marker : Nat
  encode : Nat → Nat

def stride (col : Bool) := if col then 1 else 9
def spot (b : Bank) (col : Bool) (i : Nat) := b.cursor+i*stride col
def probe {F : Type} (col : Bool) (x : Tape F) (i : Nat) := if col then x.ix i else i
def locate {F : Type} (col : Bool) (x : Tape F) (i : Nat) := if col then i else x.ix i

def setup (col : Bool) : List Atom :=
  if col then [.get 10 13,.get 10 10,.mov 11 20,.mov 14 18]
  else [.get 10 13,.mov 11 20,.get 14 18]

def bump (col : Bool) : List Atom :=
  if col then [.inc 12,.inc 13,.inc 15,.inc 19,.inc 18]
  else [.inc 12,.inc 13,.inc 15,.inc 19,.inc 18,.inc 18,.inc 18,.inc 18,.inc 18,.inc 18,.inc 18,.inc 18,.inc 18]

def body (col : Bool) := (block (setup col) ;;ₜ StencilCut.cmd) ;;ₜ block (bump col)

variable {F : Type} [Field F] [DecidableEq F] {x y z : Tape F}
  {b : Bank} {col : Bool} {d i N : Nat} {m : Sparse F}

structure At (b : Bank) (col : Bool) (i : Nat) (x : Tape F) : Prop where
  weight : x.ix 12=b.weight+i
  owners : x.ix 13=b.owners+i
  output : x.ix 15=b.output+i
  cursor : x.ix 18=spot b col i
  count : x.ix 19=i
  marker : x.ix 20=b.marker

structure Cell (b : Bank) (col : Bool) (i d : Nat) (m : Sparse F) (x : Tape F) : Prop where
  lo : 0<b.weight
  hi : 22≤b.owners
  room : b.weight<b.output
  high : 22≤b.encode (src m i)
  cur : 22≤spot b col i
  zero : x.mem 0=0
  weight : x.mem (b.weight+i)=wt m i
  owner : x.ix (b.owners+i)=b.encode (src m i)
  test : probe col x (b.encode (src m i))=b.marker ↔ src m i=d
  self : locate col x (spot b col i)=b.encode i

def Base (k : Nat) := k<10 ∨ 22≤k
structure Prepared (x y : Tape F) (col : Bool) : Prop where
  fixed : ∀ k, k≠10 → k≠11 → k≠14 → y.ix k=x.ix k
  mem : y.mem=x.mem
  src : y.ix 10=probe col x (x.ix (x.ix 13))
  dst : y.ix 11=x.ix 20
  self : y.ix 14=locate col x (x.ix 18)

theorem prepare (x : Tape F) (col : Bool) (hi : 22≤x.ix (x.ix 13)) (sp : 22≤x.ix 18) :
    ∃ y, Runs (block (setup col)) x y 4 ∧ Prepared x y col := by
  refine ⟨_,(straight x (setup col)).mono (by cases col <;> decide),?_,?_,?_,?_,?_⟩
  all_goals
    cases col <;> simp [setup,after,act,setI,put,probe,locate,Nat.reduceEqDiff]
    all_goals intros;grind

theorem advance (p : At b col i x) :
    ∃ y, Runs (block (bump col)) x y 13 ∧ At b col (i+1) y ∧
      y.mem=x.mem ∧ ∀ k, Base k → y.ix k=x.ix k := by
  refine ⟨_,(straight x (bump col)).mono (by cases col <;> decide),?_,?_,?_⟩
  · obtain ⟨a,c,e,r,t,u⟩ := p
    cases col <;> constructor <;>
      simp [bump,after,act,setI,put,Nat.reduceEqDiff,
        spot,stride,a,c,e,r,t,u]
    all_goals omega
  · cases col <;> rfl
  intro k h
  unfold Base at h
  cases col <;>
    simp [bump,after,act,setI,put,
      show k≠12 by omega,show k≠13 by omega,show k≠15 by omega,show k≠18 by omega,
      show k≠19 by omega]

structure Update (b : Bank) (i d : Nat) (m : Sparse F) (x y : Tape F) : Prop where
  zero : y.mem 0=0
  extracted : y.mem (b.output+i)=takeCoeff m d i
  weight : y.mem (b.weight+i)=wt (clear m d) i
  owner : y.ix (b.owners+i)=b.encode (src (clear m d) i)
  fixed : ∀ k, Base k → k≠b.owners+i → y.ix k=x.ix k
  stable : ∀ k, k≠b.output+i → k≠b.weight+i → y.mem k=x.mem k

theorem pull (p : At b col i x) (c : Cell b col i d m x) :
    ∃ y, Runs (body col) x y 37 ∧ At b col (i+1) y ∧ Update b i d m x y := by
  obtain ⟨a,f,s⟩ := prepare x col (by rw [p.owners,c.owner];exact c.high)
    (by rw [p.cursor];exact c.cur)
  have w := (s.fixed 12 (by decide) (by decide) (by decide)).trans p.weight
  have o := (s.fixed 13 (by decide) (by decide) (by decide)).trans p.owners
  have u := (s.fixed 15 (by decide) (by decide) (by decide)).trans p.output
  have lo := c.lo
  have hi := c.hi
  have room := c.room
  obtain ⟨r,g,h⟩ := StencilCut.run (x:=a) (by rw [s.mem,c.zero]) (by omega) (by omega)
    (by omega)
  have q : At b col i r := by
    refine ⟨(h.fixed _ (by unfold StencilCut.Fixed;decide) (by omega)).trans w,
      (h.fixed _ (by unfold StencilCut.Fixed;decide) (by omega)).trans o,
      (h.fixed _ (by unfold StencilCut.Fixed;decide) (by omega)).trans u,?_,?_,?_⟩
    · rw [h.fixed _ (by unfold StencilCut.Fixed;decide) (by omega),s.fixed _ (by decide)
        (by decide) (by decide),p.cursor]
    · rw [h.fixed _ (by unfold StencilCut.Fixed;decide) (by omega),s.fixed _ (by decide)
        (by decide) (by decide),p.count]
    · rw [h.fixed _ (by unfold StencilCut.Fixed;decide) (by omega),s.fixed _ (by decide)
        (by decide) (by decide),p.marker]
  obtain ⟨y,l,t,e,k⟩ := advance q
  have test : a.ix 10=a.ix 11 ↔ src m i=d := by
    rw [s.src,s.dst,p.owners,c.owner,p.marker];exact c.test
  have self : a.ix 14=b.encode i := by rw [s.self,p.cursor,c.self]
  refine ⟨y,(f.seq g).seq l,t,by rw [e,h.zero],?_,?_,?_,?_,?_⟩
  · rw [e,←u,h.dst,StencilCut.coeff,w,s.mem,c.weight]
    simp only [test]
  · rw [e,←w,h.weight,StencilCut.wt_clear,w,s.mem,c.weight]
    simp only [test]
  · have own := h.owner
    rw [o,self,s.fixed (b.owners+i) (by omega) (by omega) (by omega),c.owner] at own
    rw [k _ (by unfold Base;omega),own,StencilCut.src_clear]
    simp only [test]
    split <;> rfl
  · intro j hj ne
    unfold Base at hj
    rw [k _ hj,h.fixed _ (by unfold StencilCut.Fixed;omega) (by omega),
      s.fixed _ (by omega) (by omega) (by omega)]
  intro j nj nj'
  rw [e,h.stable _ (by omega) (by omega),s.mem]

#print axioms prepare
#print axioms advance
#print axioms pull
end StencilPull
