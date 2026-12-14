import StencilCode
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
An explicit nine-word descriptor emitter. Two additional index stores
publish the raw-label map and the reverse cache-to-digit link. Scratch
register 7 and the advancing descriptor pointer in 10 are the only low
indices changed. No field value is read.
-/
namespace StencilDump
open Lean.Grind StencilCode ParityMachine
open RollCode (Tape setI)
variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F} {k : Nat}

def push (i : Nat) : List Atom := [.save 10 (11+i),.inc 10]
def chunk : Nat → Cmd
  | 0 => .skip
  | i+1 => chunk i ;;ₜ block (push i)

structure Written (x y : Tape F) (n : Nat) : Prop where
  mem : y.mem=x.mem
  ptr : y.ix 10=x.ix 10+n
  stable : ∀ k, k≠10 → (k<x.ix 10 ∨ x.ix 10+n≤k) → y.ix k=x.ix k
  value : ∀ k, k<n → y.ix (x.ix 10+k)=x.ix (11+k)

theorem dump (x : Tape F) (lo : 22≤x.ix 10) (le : k≤9) :
    ∃ y, Runs (chunk k) x y (2*k) ∧ Written x y k := by
  induction k with
  | zero =>
    exact ⟨x,⟨0,.skip _,by omega⟩,rfl,rfl,fun _ _ _ => rfl,fun _ h => by omega⟩
  | succ i ih =>
    obtain ⟨y,e,h⟩ := ih (by omega)
    have p := h.ptr
    have v := h.stable (11+i) (by omega) (by omega)
    refine ⟨_,(e.seq (straight y (push i))).mono (by simp [push];omega),
      h.mem,?_,?_,?_⟩
    · simp only [push,after,act,setI,put,if_true,show 10≠x.ix 10+i by omega,if_false,p,Nat.add_assoc]
    · intro j ne outside
      have eq := h.stable j ne (by omega)
      simp [push,after,act,setI,put,ne,show j≠y.ix 10 by omega,eq]
    intro j hj
    by_cases eq : j=i
    · subst j
      simp [push,after,act,setI,put,v,p,show x.ix 10+i≠10 by omega]
    have hval := h.value j (by omega)
    simp [push,after,act,setI,put,hval,show x.ix 10+j≠10 by omega,
      show x.ix 10+j≠y.ix 10 by omega]

def extras : List Atom :=
  [.save 8 10,.mov 7 10,.inc 7,.inc 7,.inc 7,.inc 7,.inc 7,.inc 7,.inc 7,.save 20 7]
def cmd := block extras ;;ₜ chunk 9

structure Shape (x : Tape F) : Prop where
  low : 22≤x.ix 8
  left : x.ix 8<x.ix 10
  right : x.ix 10+9≤x.ix 20

structure Linked (x y : Tape F) : Prop where
  mem : y.mem=x.mem
  label : y.ix (x.ix 8)=x.ix 10
  cache : y.ix (x.ix 20)=x.ix 10+7
  stable : ∀ k, k≠7 → k≠x.ix 8 → k≠x.ix 20 → y.ix k=x.ix k

omit [DecidableEq F] in
theorem link (h : Shape x) : Linked x (after x extras) := by
  obtain ⟨lo,left,right⟩ := h
  have a : 20≠x.ix 8 := by omega
  have b : 10≠x.ix 8 := by omega
  have c : x.ix 8≠x.ix 20 := by omega
  have d : x.ix 8≠7 := by omega
  refine ⟨rfl,?_,?_,?_⟩
  · simp [extras,after,act,setI,put,a,b,c,d]
  · simp [extras,after,act,setI,put,a,b]
  intro k n1 n2 n3
  simp [extras,after,act,setI,put,a,n1,n2,n3]

structure Result (x y : Tape F) : Prop where
  mem : y.mem=x.mem
  ptr : y.ix 10=x.ix 10+9
  label : y.ix (x.ix 8)=x.ix 10
  cache : y.ix (x.ix 20)=x.ix 10+7
  value : ∀ k, k<9 → y.ix (x.ix 10+k)=x.ix (11+k)
  stable : ∀ k, k≠7 → k≠10 → k≠x.ix 8 → k≠x.ix 20 →
    k<x.ix 10 ∨ x.ix 10+9≤k → y.ix k=x.ix k

theorem run (h : Shape x) : ∃ y, Runs cmd x y 28 ∧ Result x y := by
  have r := link h
  obtain ⟨lo,left,right⟩ := h
  have p := r.stable 10 (by omega) (by omega) (by omega)
  obtain ⟨y,e,z⟩ := dump (after x extras) (by omega) (by decide : 9≤9)
  refine ⟨y,(straight x extras).seq e,z.mem.trans r.mem,by rw [z.ptr,p],
    (z.stable _ (by omega) (by omega)).trans r.label,
    (z.stable _ (by omega) (by omega)).trans r.cache,?_,?_⟩
  · intro k hk
    rw [←p,z.value k hk]
    exact r.stable _ (by omega) (by omega) (by omega)
  intro k a b c d f
  exact (z.stable _ b (by omega)).trans (r.stable _ a c d)

#print axioms dump
#print axioms link
#print axioms run
end StencilDump
