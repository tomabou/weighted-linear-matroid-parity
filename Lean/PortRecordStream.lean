import PortRecordQueue

/-! Physical full construction of a valid complete winner heap. A
sorted label list is consumed once. After k inspection steps, exactly
the selected leaves below k are present. Every other leaf remains
blank. Ancestors are valid after every single iteration. -/
namespace PortRecordArena.Zone
open Lean.Grind ParityCode ParityMachine PortChart PortDeadlineModel PortDeadlineTree
open PortRecordRoute (traceAt ord)
open PortDeadlineMerge (cell)

variable {F P : Type} {g : Zone} {x y z : Ctrl F P} {i : Nat} {xs : List Nat}

def streamFee (g : Zone) := g.size*(28*g.depth+20)+1

structure Cursor (g : Zone) (x : Ctrl F P) (xs : List Nat) (i : Nat) : Prop where
  ptr : x.index 88=g.id i
  bound : x.index 89=g.endKey
  axis : x.index 90=i
  queue : g.Queue x xs i

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P}

structure Progress (g : Zone) (x : Ctrl F P) (xs : List Nat) (i : Nat) : Prop
    extends g.Resident x, g.Cursor x xs i where
  tree : (g.heap.state x).Valid
  occupied : ∀ w, (g.heap.state x).at w =
    if ord w<i ∧ ord w∈xs then cand x (g.id (ord w)) else none

omit [Field F] [DecidableEq F] [IntModule P] in
theorem Blank.start (b : g.Blank x) (c : g.Cursor x xs 0) : g.Progress x xs 0 := by
  refine ⟨b.toResident,c,?_,?_⟩
  · rw [b.initial]
    exact Tree.empty_valid _
  intro w
  rw [b.initial,Tree.empty_at,ite_eq_right (by omega)]

theorem advance (sc : Scalars P) (r : g.Resident y) (q : g.Cursor x xs i)
    (v : g.Visit x y (if i∈xs then 1 else 0)) :
    let z := after sc y bump
    g.Guard x z ∧ g.Resident z ∧ g.Cursor z xs (i+1) ∧ g.heap.state z=g.heap.state y := by
  let z := after sc y bump
  have same (j : Nat) (a : j≠88) (b : j≠90) : z.index j=y.index j := by
    simp only [z,bump,after,act,setI,put,ite_eq_right a,ite_eq_right b]
  have w : g.Guard y z :=
    ⟨fun _ h _ => same _ (by omega) (by omega),rfl,rfl,rfl⟩
  have f := v.toGuard.thenDo w
  refine ⟨f,w.resident r,⟨?_,v.endPtr.trans q.bound,?_,q.queue.moved f v.read v.stop⟩,?_⟩
  · change y.index 88+3=g.id (i+1)
    rw [v.ptr,q.ptr]
    unfold id PortRecordStride.addr
    omega
  · exact congrArg Nat.succ (v.axis.trans q.axis)
  apply HeapLayout.state_same
  intro k m
  have := (r.sep.bounds _ m).2.2.1
  unfold cell
  rw [same _ (by omega) (by omega)]
  rfl

set_option maxHeartbeats 1400000

theorem stepRun (p : g.Progress x xs i) (hi : i<g.size) :
    ∃ z, Runs sc u step x z (28*g.depth+18) ∧ g.Guard x z ∧ g.Progress z xs (i+1) := by
  obtain ⟨y,r,v,t⟩ := visit (sc:=sc) (u:=u) p.toResident hi p.ptr p.queue p.axis
  obtain ⟨keep,f,c,s⟩ := advance sc (v.toGuard.resident p.toResident) p.toCursor v
  let z := after sc y bump
  have coeff : ∀ j, cand z j=cand x j := by
    intro j
    unfold cand PortDeadlineMerge.key
    rw [show z.value=x.value from keep.val]
  refine ⟨z,r.seq (straight sc u y bump),keep,⟨f,c,?_,?_⟩⟩
  · rw [s,t]
    split
    · exact Tree.set_valid _ _ _ p.tree
    exact p.tree
  intro w
  rw [s,t,coeff]
  by_cases hit : i∈xs
  · rw [ite_eq_left hit,Tree.set_at]
    have eqv : traceAt g.depth i = w ↔ ord w=i :=
      ⟨fun e => e ▸ PortRecordRoute.index hi,fun e =>
        PortRecordRoute.inj ((PortRecordRoute.index hi).trans e.symm)⟩
    by_cases eq : ord w=i
    · rw [ite_eq_left (eqv.mpr eq),eq,ite_eq_left ⟨by omega,hit⟩]
    rw [ite_eq_right (mt eqv.mp eq),p.occupied]
    have lt : ord w<i+1 ↔ ord w<i := by omega
    simp only [lt]
  rw [ite_eq_right hit,p.occupied]
  have eqv : ord w<i+1 ∧ ord w∈xs ↔ ord w<i ∧ ord w∈xs := by
    constructor
    · intro m
      have ne : ord w ≠ i := fun e => hit (e ▸ m.2)
      exact ⟨by omega,m.2⟩
    exact fun m => ⟨by omega,m.2⟩
  simp only [eqv]

theorem run (b : g.Blank x) (c : g.Cursor x xs 0) :
    ∃ z, Runs sc u stream x z g.streamFee ∧ g.Guard x z ∧ g.Progress z xs g.size := by
  let I (i : Nat) (y : Ctrl F P) := g.Guard x y ∧ g.Progress y xs i
  refine iterate (d:=.le 89 88) (body:=step) (n:=g.size) (k:=28*g.depth+18)
    I ⟨Guard.same _ _,b.start c⟩ ?_ ?_
  · rintro i h y ⟨r,p⟩
    obtain ⟨z,a,e,f⟩ := stepRun (sc:=sc) (u:=u) p h
    exact ⟨by rw [test,p.ptr,p.bound];unfold id endKey PortRecordStride.addr;omega,
      z,a,r.thenDo e,f⟩
  rintro y ⟨_,p⟩
  rw [test,p.ptr,p.bound]
  exact Nat.le_refl _

#print axioms Blank.start
#print axioms advance
#print axioms stepRun
#print axioms run

end PortRecordArena.Zone
