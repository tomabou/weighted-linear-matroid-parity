import RollLoops
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
One fixed local map on a tape. Field register zero is scratch zero,
1..a are inputs, and the following fee positions are gate temporaries.
All input/output slots outside this constant bank are indirect accesses.
-/
namespace RollScalar
open Lean.Grind RollCode RollLoops ParityMachine
open TensorTape (Circuit Live Realizes)

abbrev Map := Circuit Nat Nat
def slot (i : Nat) := 1+i
def limit (a : Nat) (c : Map) := 1+a+c.fee
def ref (a : Nat) (c : Map) := c.ref slot (1+a)
def fetch (a : Nat) := unroll (fun i => .atom (.load (slot i) (ptr i))) a
def kernel (a : Nat) (c : Map) := Cmd.gates (1+a) (c.gen slot (1+a))
def write (r : Nat → Nat) (b : Nat) :=
  unroll (fun i => .atom (.store 2 (r i)) ;;ₛ .atom (.inc 2)) b

variable {F : Type} [Field F] [DecidableEq F]

def input (x : Tape F) (i : Nat) := x.mem (x.ix (ptr i))

structure Loaded (x : Tape F) (a : Nat) (y : Tape F) : Prop where
  fixed : y.ix = x.ix
  zero : y.mem 0 = 0
  high : ∀ j, 1+a ≤ j → y.mem j = x.mem j
  reg : ∀ i, i < a → y.mem (slot i) = input x i

theorem load {x : Tape F} {a : Nat} (zero : x.mem 0 = 0)
    (safe : ∀ i, i < a → 1+a ≤ x.ix (ptr i)) :
    ∃ t, Runs (fetch a) x t a ∧ Loaded x a t := by
  have start : Loaded x 0 x := ⟨rfl,zero,fun _ _ => rfl,fun _ h => by omega⟩
  have step (i : Nat) (hi : i < a) (s : Tape F) (h : Loaded x i s) :
      ∃ t, Runs (.atom (.load (slot i) (ptr i))) s t 1 ∧ Loaded x (i+1) t := by
    have big : 1+i ≤ x.ix (ptr i) := by have := safe i hi;omega
    refine ⟨_,Runs.atom _ _,h.fixed,?_,?_,?_⟩
    · have ne : 0 ≠ slot i := by unfold slot;omega
      simp [act,setF,put,ne,h.zero]
    · intro j hj
      have ne : j ≠ slot i := by unfold slot;omega
      simpa only [act,setF,put,ne,if_false] using h.high j (by omega)
    · intro j hj
      by_cases eq : j=i
      · subst j
        simp only [act,setF,put,if_true,h.fixed,h.zero,Semiring.add_zero,h.high _ big,input]
      · have ne : slot j ≠ slot i := by unfold slot;omega
        simpa only [act,setF,put,ne,if_false] using h.reg j (by omega)
  simpa only [fetch,Nat.mul_one] using
    each (f:=fun i => .atom (.load (slot i) (ptr i))) (Loaded x) start step

theorem keep_high {gs : List TensorTape.Gate} {k i : Nat} {m l : Nat → F}
    (run : TensorTape.run gs k m = some l) (hi : k+gs.length ≤ i) : l i = m i := by
  induction gs generalizing k m with
  | nil => cases run; rfl
  | cons g gs ih =>
    rw [TensorTape.run] at run
    cases e : TensorTape.eval m g with
    | none => rw [e] at run; contradiction
    | some z =>
      rw [e,Option.bind_some] at run
      rw [List.length_cons] at hi
      exact (ih run (by omega)).trans (by simp [put,show i ≠ k by omega])

structure Computed (x : Tape F) (a b : Nat) (c : Map) (f : (Nat → F) → Nat → F)
    (t : Tape F) : Prop where
  fixed : t.ix = x.ix
  zero : t.mem 0 = 0
  high : ∀ j, limit a c ≤ j → t.mem j = x.mem j
  out : ∀ i, i < b → ref a c i < limit a c ∧ t.mem (ref a c i) = f (input x) i

def Law (a b : Nat) (c : Map) (f : (Nat → F) → Nat → F) :=
  Realizes c (fun i => i<a) (fun j => j<b) f

theorem compute {x : Tape F} {a b : Nat} {c : Map} {f : (Nat → F) → Nat → F}
    (law : Law a b c f) (zero : x.mem 0 = 0)
    (safe : ∀ i, i < a → 1+a ≤ x.ix (ptr i)) :
    ∃ t, Runs (fetch a ;;ₛ kernel a c) x t (a+c.fee) ∧ Computed x a b c f t := by
  obtain ⟨s,e,h⟩ := load zero safe
  have live : Live (fun i => i<a) slot (1+a) s.mem (input x) := by
    intro i hi
    exact ⟨by unfold slot;omega,h.reg i hi⟩
  obtain ⟨y,run,out⟩ := law slot (1+a) s.mem (input x) live
  have one : Runs (kernel a c) s {s with mem:=y} c.fee :=
    ⟨_,.gates run,by rw [c.count]; exact Nat.le_refl _⟩
  refine ⟨_,e.seq one,h.fixed,(TensorTape.keep run (by omega : 0<1+a)).trans h.zero,?_,out⟩
  intro j hj
  unfold limit at hj
  exact (keep_high run (by rw [c.count]; exact hj)).trans (h.high j (by omega))

structure Written (x : Tape F) (r : Nat → Nat) (k : Nat) (y : Tape F) : Prop where
  fixed : ∀ j, j ≠ 2 → y.ix j = x.ix j
  endPtr : y.ix 2 = x.ix 2 + k
  same : ∀ j, j < x.ix 2 ∨ x.ix 2 + k ≤ j → y.mem j = x.mem j
  data : ∀ i, i < k → y.mem (x.ix 2+i) = x.mem (r i)

theorem store {x : Tape F} {b : Nat} {r : Nat → Nat}
    (zero : x.mem 0 = 0) (pos : 0 < x.ix 2) (safe : ∀ i, i < b → r i < x.ix 2) :
    ∃ t, Runs (write r b) x t (b*2) ∧ Written x r b t := by
  apply each (Written x r)
  · exact ⟨fun _ _ => rfl,rfl,fun _ _ => rfl,fun _ h => by omega⟩
  intro i hi y h
  refine ⟨_,(Runs.atom _ (.store 2 (r i))).seq (Runs.atom _ (.inc 2)),?_,?_,?_,?_⟩
  · intro j ne
    simpa only [act,setI,setF,put,ne,if_false] using h.fixed j ne
  · simp [act,setI,setF,put,h.endPtr,Nat.add_assoc]
  · intro j hj
    have ne : j ≠ y.ix 2 := by rw [h.endPtr];omega
    simpa only [act,setI,setF,put,ne,if_false] using h.same j (by omega)
  · intro j hj
    by_cases e : j=i
    · subst j
      simp only [act,setI,setF,put,h.endPtr,if_true,h.same (r i) (Or.inl (safe _ hi)),
        h.same 0 (Or.inl pos),zero,Semiring.add_zero]
    · have ne : x.ix 2+j ≠ y.ix 2 := by rw [h.endPtr];omega
      simpa only [act,setI,setF,put,ne,if_false] using h.data j (by omega)

def row (a b : Nat) (c : Map) := (fetch a ;;ₛ kernel a c) ;;ₛ write (ref a c) b
def rowCost (a b : Nat) (c : Map) := (a+c.fee)+b*2

structure Output (x : Tape F) (a b : Nat) (c : Map) (f : (Nat → F) → Nat → F)
    (y : Tape F) : Prop where
  fixed : ∀ j, j ≠ 2 → y.ix j = x.ix j
  endPtr : y.ix 2 = x.ix 2 + b
  zero : y.mem 0 = 0
  same : ∀ j, limit a c ≤ j → j < x.ix 2 ∨ x.ix 2+b ≤ j → y.mem j = x.mem j
  data : ∀ i, i < b → y.mem (x.ix 2+i) = f (input x) i

theorem one {x : Tape F} {a b : Nat} {c : Map} {f : (Nat → F) → Nat → F}
    (law : Law a b c f) (zero : x.mem 0 = 0)
    (safe : ∀ i, i < a → 1+a ≤ x.ix (ptr i)) (dest : limit a c ≤ x.ix 2) :
    ∃ t, Runs (row a b c) x t (rowCost a b c) ∧ Output x a b c f t := by
  obtain ⟨s,left,h⟩ := compute law zero safe
  have space : limit a c ≤ s.ix 2 := by rw [h.fixed];exact dest
  have pos : 0 < s.ix 2 := by unfold limit at space;omega
  have slots (i : Nat) (hi : i<b) : ref a c i < s.ix 2 :=
    Nat.lt_of_lt_of_le (h.out i hi).1 space
  obtain ⟨t,right,w⟩ := store h.zero pos slots
  refine ⟨t,left.seq right,?_,?_,(w.same 0 (Or.inl pos)).trans h.zero,?_,?_⟩
  · intro j hj; rw [w.fixed j hj,h.fixed]
  · rw [w.endPtr,h.fixed]
  · intro j hj openSlot
    rw [←h.fixed] at openSlot
    exact (w.same j openSlot).trans (h.high j hj)
  · intro i hi
    rw [←h.fixed,w.data i hi,(h.out i hi).2]

#print axioms load
#print axioms compute
#print axioms store
#print axioms one
end RollScalar
