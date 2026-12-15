import StencilBump
import FiveBound
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
A literal unary square-root loop. Register 1 initially contains the
logical dimension n. At exit it contains ceil(sqrt n), not the width
of the padded physical matrix. The total number of charged instructions
is at most 44*n for positive n, including tests and loop jumps.
-/
namespace StencilWidth
open Lean.Grind StencilCode ParityMachine
open RollCode (Tape setI)
open FiveBound (width width_cover width_iff width_le rounded)

def init : List Atom := [.set 2 0,.set 3 0]
def finish : List Atom := [.inc 2,.inc 3]
def step := (StencilBump.cmd 2 3 ;;ₜ StencilBump.cmd 2 3) ;;ₜ block finish
def cmd := (block init ;;ₜ .loop 2 1 step) ;;ₜ .atom (.mov 1 3)

variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F} {n i : Nat}

def outside (k : Nat) := k≠1 ∧ k≠2 ∧ k≠3 ∧ k≠7

structure State (x y : Tape F) (i : Nat) : Prop where
  mem : y.mem=x.mem
  fixed : ∀ k, outside k → y.ix k=x.ix k
  limit : y.ix 1=x.ix 1
  power : y.ix 2=i^2
  count : y.ix 3=i

theorem next (p : State x y i) :
    ∃ z, Runs step y z (8*i+6) ∧ State x z (i+1) := by
  obtain ⟨a,f,r⟩ := StencilBump.run (by decide : 2≠7) (by decide : 3≠7) (by decide) p.count
  obtain ⟨b,g,s⟩ := StencilBump.run (by decide : 2≠7) (by decide : 3≠7) (by decide)
    ((r.fixed 3 (by decide) (by decide)).trans p.count)
  have same (k : Nat) (h : k≠2 ∧ k≠7 ∧ k≠3) : (after b finish).ix k=y.ix k := by
    have e := (s.fixed k h.2.1 h.1).trans (r.fixed k h.2.1 h.1)
    simp [finish,after,act,setI,put,h.1,h.2.2,e]
  refine ⟨_,((f.seq g).seq (straight b finish)).mono (by unfold StencilBump.fee;simp [finish];omega),
    s.mem.trans (r.mem.trans p.mem),fun k h => (same k (by unfold outside at h;omega)).trans
      (p.fixed k h),(same _ (by decide)).trans p.limit,?_,?_⟩
  · simp [finish,after,act,setI,put,s.value,r.value,p.power,Nat.pow_two,
      Nat.add_mul,Nat.mul_add]
    omega
  simp [finish,after,act,setI,put,s.fixed 3 (by decide) (by decide),
    r.fixed 3 (by decide) (by decide),p.count]

theorem run (hn : 0<n) (input : x.ix 1=n) :
    ∃ y, Runs cmd x y (44*n) ∧ y.ix 1=width n ∧ y.mem=x.mem ∧
      ∀ k, outside k → y.ix k=x.ix k := by
  have first : State x (after x init) 0 := by
    refine ⟨rfl,?_,rfl,rfl,rfl⟩
    intro k ok
    simp [init,after,act,setI,put,ok.2.1,ok.2.2.1]
  obtain ⟨y,g,r⟩ := iterate (i:=2) (j:=1) (n:=width n) (k:=8*width n+6)
    (body:=step) (fun i y => State x y i) first
    (by
      intro i lt y p
      obtain ⟨z,e,t⟩ := next p
      refine ⟨?_,z,e.mono (by omega),t⟩
      rw [p.power,p.limit,input]
      exact Nat.lt_of_not_ge (fun bad => Nat.not_le_of_lt lt (width_iff.mpr bad)))
    (by intro y p;rw [p.power,p.limit,input];exact width_cover _)
  refine ⟨_,(((straight x init).seq g).seq (Runs.atom y (.mov 1 3))).mono ?_,
    r.count,r.mem,?_⟩
  · have sq := rounded hn
    have := width_le hn
    simp only [init,List.length_cons,List.length_nil,Nat.mul_add,
      Nat.mul_left_comm (width n) 8,Nat.pow_two] at *
    omega
  intro k ok
  simpa [act,setI,put,ok.1] using r.fixed k ok

#print axioms next
#print axioms run
end StencilWidth
