import StencilPivotQueue
import StencilShearOne
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
A fixed index program recovers the stream cursor after *any* number
of materializations. R denotes the right-owner bank; K = R+10N. This
sum uses N unary iterations, not an index addition instruction.
-/
namespace StencilPivotFetch
open Lean.Grind StencilCode StencilPort StencilPivotQueue StencilPivotCursor
  StencilQuiet ParityMachine
open StencilRelink (Buffer)
open RollCode (Tape setI)
open TensorBlocks (Table)
open FiveStore (Store)
variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F} {s : Store F}
  {t : Table} {D N w d r : Nat} {xs : Pairs}

def locate (t : Table) := .atom (.mov 10 (header t+5)) ;;ₜ .part (RollTally.tally 10 1 10)
def read : List Atom := [.get 11 10,.mov 12 10,.inc 12,.get 12 12]
def seek (t : Table) := locate t ;;ₜ block read
def fee (N : Nat) := 1+(N*(10+3)+2)+4

structure Ready (t : Table) (s : Store F) (N w D : Nat) (y : Tape F) (xs : Pairs) : Prop where
  buffer : Buffer t s N w D y
  queue : Queue t N D y xs
  key : y.ix 10=StencilPivotCursor.key D N
  head : y.ix 11=y.ix (StencilPivotCursor.key D N)
  stop : y.ix 12=y.ix (StencilPivotCursor.key D N+1)

theorem find (b : Buffer t s N w D x) :
    ∃ y, Runs (locate t) x y (1+(N*(10+3)+2)) ∧ Hold x y ∧ y.ix 10=key D N := by
  let z := act x (.mov 10 (header t+5))
  obtain ⟨y,⟨j,g,l⟩,q⟩ := RollTally.run z (by decide : 10≠4) (by decide : 1≠4) (by decide) 10
  have n : z.ix 1=N := b.live.factors.dim
  have r : z.ix 10=x.ix (header t+5) := rfl
  have ptr := b.ptr
  rw [n] at q l
  refine ⟨y,(Runs.atom x (.mov 10 (header t+5))).seq ⟨_,.part g,l⟩,
    ⟨?_,fun i _ _ => congrFun q.mem i⟩,?_⟩
  · intro k h
    unfold Fixed at h
    by_cases e : k=4
    · subst k;exact q.cursor.trans b.live.factors.rows.symm
    rw [q.fixed _ e (by omega)]
    simp [z,act,setI,put,show k≠10 by omega]
  rw [q.acc,r]
  unfold key;omega

omit [DecidableEq F] in
theorem reading (h : 27≤x.ix 10) :
    Hold x (after x read) ∧ (after x read).ix 10=x.ix 10 ∧
    (after x read).ix 11=x.ix (x.ix 10) ∧ (after x read).ix 12=x.ix (x.ix 10+1) := by
  refine ⟨⟨?_,fun _ _ _ => rfl⟩,rfl,rfl,?_⟩
  · intro k hk
    unfold Fixed at hk
    simp [read,after,act,setI,put,show k≠11 by omega,show k≠12 by omega]
  simp [read,after,act,setI,put,show x.ix 10+1≠11 by omega,show x.ix 10+1≠12 by omega]

theorem prepare (b : Buffer t s N w D x) (q : Queue t N D x xs) :
    ∃ y, Runs (seek t) x y (fee N) ∧ Ready t s N w D y xs ∧
      StencilRelink.Frame t N D x y := by
  obtain ⟨z,e,f,h⟩ := find b
  have lo := floor b
  obtain ⟨a,i,j,k⟩ := reading (x:=z) (by omega)
  obtain ⟨l,r⟩ := StencilShearOne.low b (f.trans a)
  refine ⟨_,e.seq (straight z read),⟨l,q.hold r,i.trans h,?_,?_⟩,r⟩
  · rw [j,h,a.fixed _ (by unfold Fixed;omega)]
  rw [k,h,a.fixed _ (by unfold Fixed;omega)]

omit [DecidableEq F] in
theorem empty (p : Ready t s N w D x []) : x.ix 12≤x.ix 11 := by
  rw [p.stop,p.head,p.queue.stop,List.length_nil,Nat.mul_zero,Nat.add_zero]
  exact Nat.le_refl _

omit [DecidableEq F] in
theorem more (p : Ready t s N w D x ((d,r)::xs)) : x.ix 11<x.ix 12 := by
  rw [p.stop,p.head,p.queue.stop,List.length_cons]
  omega

def pull : List Atom := [.get 22 11,.inc 11,.get 23 11,.inc 11]
def cmd := block pull ;;ₜ .atom (.save 10 11)

theorem consume (p : Ready t s N w D x ((d,r)::xs)) :
    ∃ y, Runs cmd x y 5 ∧ Buffer t s N w D y ∧ Queue t N D y xs ∧
      y.ix 22=d ∧ y.ix 23=r ∧ Stable t N D x y := by
  let z := after x pull
  have q := p.queue
  have h : Hold x z := by
    refine ⟨?_,fun _ _ _ => rfl⟩
    intro k hk
    unfold Fixed at hk
    simp [z,pull,after,act,setI,put,show k≠11 by omega,show k≠22 by omega,show k≠23 by omega]
  obtain ⟨b,f⟩ := StencilShearOne.low p.buffer h
  have a := q.hold f
  have low := a.low
  have lo := floor p.buffer
  have ptr : z.ix 10=key D N := p.key
  have base : z.ix 11=z.ix (key D N)+2 := by
    rw [h.fixed (key D N) (by unfold Fixed;omega),←p.head]
    rfl
  have src : z.ix 22=d := by
    change x.ix (x.ix 11)=d
    rw [p.head];exact q.data.1
  have line : z.ix 23=r := by
    have big := q.base
    have i := p.head
    simp [z,pull,after,act,setI,put,show x.ix 11+1≠11 by omega,
      show x.ix 11+1≠22 by omega]
    rw [i];exact q.data.2.1
  obtain ⟨g,j⟩ := update b (by omega) (z.ix 11)
  let y := setI z (key D N) (z.ix 11)
  have step : Runs (.atom (.save 10 11)) z y 1 := by
    have v : act z (.save 10 11)=y := by simp only [act,y,ptr]
    rw [←v];exact Runs.atom _ _
  exact ⟨y,(straight x pull).seq step,g,a.advance j (by simpa [y,setI,put] using base),
    by simpa [y,setI,put,show 22≠key D N by omega] using src,
    by simpa [y,setI,put,show 23≠key D N by omega] using line,(Stable.frame f).trans j⟩

#print axioms find
#print axioms prepare
#print axioms consume
end StencilPivotFetch
