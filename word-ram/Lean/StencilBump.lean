import StencilCode
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! Add the number in any unchanged source register by an actual unary
loop. Only index 7 is scratch. This construction has no word-add opcode. -/
namespace StencilBump
open Lean.Grind StencilCode ParityMachine
open RollCode (Tape setI)

def incs (a : Nat) : List Atom := [.inc a,.inc 7]
def cmd (a d : Nat) := .atom (.set 7 0) ;;ₜ .loop 7 d (block (incs a))
def fee (n : Nat) := 4*n+2

variable {F : Type} [Field F] [DecidableEq F] {x y : Tape F} {a d n : Nat}
structure Result (x y : Tape F) (a n : Nat) : Prop where
  mem : y.mem=x.mem
  value : y.ix a=x.ix a+n
  fixed : ∀ k, k≠7 → k≠a → y.ix k=x.ix k

theorem run (na : a≠7) (nd : d≠7) (ne : a≠d) (h : x.ix d=n) :
    ∃ y, Runs (cmd a d) x y (fee n) ∧ Result x y a n := by
  let I (i : Nat) (y : Tape F) := Result x y a i ∧ y.ix 7=i
  have first : I 0 (act x (.set 7 0)) :=
    ⟨⟨rfl,by simp [act,setI,put,na],fun _ k _ => by simp [act,setI,put,k]⟩,rfl⟩
  obtain ⟨y,g,r⟩ := iterate (i:=7) (j:=d) (body:=block (incs a)) (k:=2) (n:=n) I first
    (by
      intro i lt z old
      obtain ⟨u,v⟩ := old
      refine ⟨by rw [v,u.fixed _ nd (Ne.symm ne),h];exact lt,_,straight z _,
        ⟨u.mem,?_,?_⟩,?_⟩
      · simp [incs,after,act,setI,put,na,u.value,Nat.add_assoc]
      · intro k b c
        simpa [incs,after,act,setI,put,b,c] using u.fixed k b c
      simp [incs,after,act,setI,put,Ne.symm na,v])
    (by intro z u;rw [u.2,u.1.fixed _ nd (Ne.symm ne),h];exact Nat.le_refl _)
  exact ⟨y,((Runs.atom x (.set 7 0)).seq g).mono (by unfold fee;omega),r.1⟩

#print axioms run
end StencilBump
