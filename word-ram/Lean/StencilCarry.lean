import StencilCode
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! O(1) update of consecutive radix-w coordinates: initialize the
remainder-plus-one test and loop at most once, clearing the carry. -/
namespace StencilCarry
open Lean.Grind StencilCode ParityMachine
open RollCode (Tape setI)

def before : List Atom := [.inc 19,.mov 7 19,.inc 7]
def afterCarry : List Atom := [.inc 18,.set 19 0,.set 7 0]
def cmd := block before ;;ₜ .loop 5 7 (block afterCarry)

variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F} {i w : Nat}

structure Result (x y : Tape F) (i w : Nat) : Prop where
  mem : y.mem=x.mem
  q : y.ix 18=(i+1)/w
  r : y.ix 19=(i+1)%w
  fixed : ∀ k, k≠7 → k≠18 → k≠19 → y.ix k=x.ix k

theorem digits {j q r : Nat} (pos : 0<w) (eq : j=q*w+r) (small : r<w) :
    j/w=q ∧ j%w=r := by
  rw [eq,Nat.mul_comm,Nat.mul_add_div pos,Nat.mul_add_mod,Nat.div_eq_of_lt small,
    Nat.mod_eq_of_lt small,Nat.add_zero]
  exact ⟨rfl,rfl⟩

theorem run (pos : 0<w) (width : x.ix 5=w) (major : x.ix 18=i/w) (minor : x.ix 19=i%w) :
    ∃ y, Runs cmd x y 9 ∧ Result x y i w := by
  let z := after x before
  have test : z.ix 7=i%w+1+1 := by simp [z,before,after,act,setI,put,minor]
  have cap : z.ix 5=w := width
  have eq := Nat.div_add_mod i w
  rw [Nat.mul_comm] at eq
  by_cases carry : i%w+1<w
  · have pr := digits (j:=i+1) (q:=i/w) pos (by omega) carry
    have e : Runs (.loop 5 7 (block afterCarry)) z z 1 :=
      ⟨1,.stop (by omega),Nat.le_refl _⟩
    refine ⟨z,((straight x before).seq e).mono (by decide),rfl,?_,?_,?_⟩
    · exact major.trans pr.1.symm
    · simp [z,before,after,act,setI,put,minor,pr.2]
    intro k a _ c
    simp [z,before,after,act,setI,put,a,c]
  have lt := Nat.mod_lt i pos
  have pr := digits (j:=i+1) (q:=i/w+1) (r:=0) pos
    (by rw [Nat.succ_mul];omega) pos
  let y := after z afterCarry
  have stop : y.ix 7≤y.ix 5 := Nat.zero_le _
  have e : Runs (.loop 5 7 (block afterCarry)) z y 6 := by
    obtain ⟨m,g,lim⟩ := straight z afterCarry
    exact ⟨_,.again (by omega) g (.stop stop),by simp [afterCarry] at lim;omega⟩
  refine ⟨y,(straight x before).seq e,rfl,?_,?_,?_⟩
  · simp [y,z,before,afterCarry,after,act,setI,put,major,pr.1]
  · exact pr.2.symm
  intro k a b c
  simp [y,z,before,afterCarry,after,act,setI,put,a,b,c]

#print axioms digits
#print axioms run
end StencilCarry
