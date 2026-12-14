import PortSeedSeek

/-! One full pass, with a telescoping bound on all finger increments.
The exclusive end is never dereferenced, including the empty class. -/
namespace PortSeedPair
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart
open PortLaunch.Records (ptr)
open PeelArray (Block)
set_option maxHeartbeats 1500000

variable {F P : Type} {x y z : Ctrl F P}
  {p q a b c d m j k : Nat} {r s : Bool} {xs : List Nat}

def Pack (x : Ctrl F P) (q leaf parent p first second : Nat)
    (row : Bool) (xs : List Nat) : Prop :=
  ∀ j (l : j<xs.length), Both x (q+12*j) (leaf+2*j) (parent+4*j)
    (ptr p xs[j]) first second row

theorem Pack.copy (h : Pack x q a b p c d s xs)
    (e : ∀ i,q≤i → i<q+12*xs.length → y.index i=x.index i) :
    Pack y q a b p c d s xs :=
  fun j l => (h j l).copy (fun _ l' u'=>e _ (by omega) (by omega))

theorem Pack.cons (first : Both x q a b (ptr p j) c d s)
    (tail : Pack x (q+12) (a+2) (b+4) p c d s xs) :
    Pack x q a b p c d s (j::xs) := by
  intro i l
  cases i with
  | zero => exact first
  | succ i =>
    have m : i<xs.length := by simpa using! l
    rw [List.getElem_cons_succ,
      show q+12*(i+1)=q+12+12*i by omega,show a+2*(i+1)=a+2+2*i by omega,
      show b+4*(i+1)=b+4+4*i by omega]
    exact tail i m

def pass (row : Bool) := loop (.le 76 75) (sender row)

structure Sweep (x y : Ctrl F P) (p : Nat) (row : Bool) (xs : List Nat) : Prop
    extends Frame x y (x.index 70) (x.index 70+12*xs.length) plain where
  data : Pack y (x.index 70) (x.index 72) (x.index 71) p (x.index (root true row))
    (x.index (root false row)) row xs
  pos : y.index 70=x.index 70+12*xs.length
  leaf : y.index 72=x.index 72+2*xs.length
  parent : y.index 71=x.index 71+4*xs.length

theorem Emitted.sweep (e : Emitted x y p j s) (f : Sweep y z p s xs)
    (hi : 100≤x.index 70) : Sweep x z p s (j::xs) := by
  have eq : x.index 70+12*(j::xs).length=y.index 70+12*xs.length := by
    rw [List.length_cons,e.pos];omega
  have h := e.toFrame
  rw [←e.pos] at h
  have wc (r) : y.index (root r s)=x.index (root r s) := by
    have := rootBounds r s
    exact h.keep _ (by unfold plain;omega) (by omega)
  have tail := f.data
  rw [e.pos,e.leaf,e.parent,wc,wc] at tail
  have head := e.data.copy (y:=z) (fun i l u => f.keep _ (by unfold plain;omega)
    (by have pos := e.pos;omega))
  refine ⟨?_,Pack.cons head tail,f.pos.trans eq.symm,?_,?_⟩
  · rw [eq]
    exact h.join f.toFrame (by rw [e.pos];omega) (by omega)
  · rw [f.leaf,e.leaf,List.length_cons];omega
  rw [f.parent,e.parent,List.length_cons];omega

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]

theorem passRun (sc : Scalars P) (u : Input F P) (row : Bool)
    (list : Block x.index (x.index 75) xs) (stop : x.index 75+xs.length=x.index 76)
    (low : 100≤x.index 75) (room : x.index 76≤x.index 70)
    (pos : x.index 77=ptr p (x.index 78))
    (after : ∀ i∈xs, x.index 78≤i)
    (before : ∀ i∈xs,i≤m) (sorted : xs.Pairwise (· < ·)) :
    ∃ y, Runs sc u (pass row) x y (5*(m-x.index 78)+55*xs.length+1) ∧ Sweep x y p row xs := by
  induction xs generalizing x with
  | nil =>
    exact ⟨x,(Runs.stop sc u (d:=.le 76 75) (by rw [test];simp at stop;omega) _).mono
      (by omega),⟨fun _ _ _=>rfl,rfl,rfl,rfl⟩,fun _ h=>by contradiction,rfl,rfl,rfl⟩
  | cons j xs ih =>
    rw [List.length_cons] at stop
    have hi : 100≤x.index 70 := by omega
    have lo := after j List.mem_cons_self
    have max := before j List.mem_cons_self
    obtain ⟨w,g,e⟩ := senderRun sc u row hi list.1 lo pos
    have loc := e.current
    have end' := e.stop
    have k := e.pos
    have next : Block w.index (w.index 75) xs := by
      rw [loc]
      exact list.2.copy (fun _ a b => e.keep _ (by unfold plain;omega) (by omega))
    have later (i) (a : i∈xs) : w.index 78≤i := by
      rw [e.name]
      exact Nat.le_of_lt ((List.pairwise_cons.mp sorted).1 i a)
    obtain ⟨z,r,f⟩ := ih next (by omega) (by omega) (by omega)
      (by rw [e.physical,e.name]) later
      (fun i a => before _ (List.mem_cons_of_mem _ a)) (List.pairwise_cons.mp sorted).2
    refine ⟨z,(Runs.again (d:=.le 76 75) (by rw [test];omega) g r).mono ?_,e.sweep f hi⟩
    rw [List.length_cons,e.name];omega

#print axioms Pack.copy
#print axioms Pack.cons
#print axioms Emitted.sweep
#print axioms passRun

end PortSeedPair
