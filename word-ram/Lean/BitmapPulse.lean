import PortBitmap
import StencilCode
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! The scan reads the current cell *before* an optional store at an
equal or smaller address. Thus a dense prefix, including a full side,
requires no copy space. Every nonzero marker is accepted. -/
namespace BitmapPulse
open Lean.Grind StencilCode ParityMachine
open RollCode (Tape setI)
variable {F : Type} [Field F] [DecidableEq F] {x : Tape F} {p q i : Nat} {R : List Nat}

def kept (k : Nat) := k≠10 ∧ k≠16 ∧ k≠17 ∧ k≠19 ∧ k≠26
theorem high {k : Nat} (h : 27≤k) : kept k := by unfold kept;omega
def bit (R : List Nat) (i : Nat) := if i∈R then 1 else 0
theorem small (R : List Nat) (i : Nat) : bit R i≤1 := by unfold bit;split <;> omega

def takeOps : List Atom := [.save 26 16,.inc 26,.set 19 0]
def moveOps : List Atom := [.inc 10,.inc 16]
def test := Cmd.loop 17 19 (block takeOps)
def step := .atom (.get 19 10) ;;ₜ test ;;ₜ block moveOps

structure Lap (x y : Tape F) (p q i b : Nat) : Prop where
  read : y.ix 10=p+1
  write : y.ix 26=q+b
  index : y.ix 16=i+1
  zero : y.ix 17=0
  fixed : ∀ k, kept k → k<q ∨ q+b≤k → y.ix k=x.ix k
  mem : y.mem=x.mem
  value : b=1 → y.ix q=i

set_option maxHeartbeats 800000 in
theorem run (low : 27≤q) (rd : x.ix 10=p) (wr : x.ix 26=q) (index : x.ix 16=i)
    (zero : x.ix 17=0) (marked : x.ix p≠0 ↔ i∈R) :
    ∃ y, Runs step x y 9 ∧ Lap x y p q i (bit R i) := by
  let a := act x (.get 19 10)
  have k : a.ix 19=x.ix p := by simp [a,act,setI,put,rd]
  have z : a.ix 17=0 := zero
  by_cases h : i∈R
  · rw [bit,if_pos h]
    let b := after a takeOps
    let y := after b moveOps
    have pos : a.ix 17<a.ix 19 := by rw [z,k];exact Nat.pos_of_ne_zero (marked.mpr h)
    have finish : b.ix 19≤b.ix 17 := by
      have f : b.ix 19=0 := rfl
      rw [f];exact Nat.zero_le _
    have going : Runs test a b 6 := by
      obtain ⟨j,t,l⟩ := straight a takeOps
      change j≤3 at l
      exact ⟨_,.again pos t (.stop finish),by omega⟩
    have g : Runs step x y 9 := (Runs.atom x (.get 19 10)).seq
      (going.seq (straight b moveOps))
    have start : a.ix 26=q := wr
    have num : a.ix 16=i := index
    have read : a.ix 10=p := rd
    refine ⟨y,g,?_,?_,?_,?_,?_,rfl,?_⟩
    · simp [y,b,takeOps,moveOps,after,act,setI,put,start,read,show 10≠q by omega]
    · simp [y,b,takeOps,moveOps,after,act,setI,put,start,show 26≠q by omega]
    · simp [y,b,takeOps,moveOps,after,act,setI,put,start,num,show 16≠q by omega]
    · simp [y,b,takeOps,moveOps,after,act,setI,put,start,z,show 17≠q by omega]
    · intro k hk hq
      unfold kept at hk
      simp [y,b,takeOps,moveOps,after,act,setI,put,start,show k≠q by omega,hk.1,hk.2.1,
        hk.2.2.2.1,hk.2.2.2.2]
      exact if_neg hk.2.2.2.1
    intro _
    simp [y,b,takeOps,moveOps,after,act,setI,put,start,num,show q≠10 by omega,
      show q≠16 by omega,show q≠19 by omega,show q≠26 by omega]
  rw [bit,if_neg h]
  have no : a.ix 19=0 := by rw [k];exact Decidable.byContradiction (fun v => h (marked.mp v))
  have done : Runs test a a 1 := ⟨1,.stop (by omega),Nat.le_refl _⟩
  let y := after a moveOps
  have g : Runs step x y 9 := ((Runs.atom x (.get 19 10)).seq
    (done.seq (straight a moveOps))).mono (by decide)
  refine ⟨y,g,?_,wr,?_,zero,?_,rfl,by omega⟩
  · simp [y,a,moveOps,after,act,setI,put,rd]
  · simp [y,a,moveOps,after,act,setI,put,index]
  intro k hk _
  simp [y,a,moveOps,after,act,setI,put,hk.1,hk.2.1,hk.2.2.2.1]

#print axioms run
end BitmapPulse
