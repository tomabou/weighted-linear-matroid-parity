import PortIndexExtract

/-! A physical price threshold for lower/upper oriented cursor cuts.
The stored endpoint's real two-word price is compared against the
already computed two-word bound, no order oracle. -/
namespace PortIndexThresholdStrict
open Lean.Grind PortChart ParityCode ParityMachine
open PortChart.PriceBank (regs ptrs lex read)
open ParityPrice (Lex)
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

def addr : List Atom := [.mov 94 62,.inc 94]
def answer (d : Nat) : Cmd := block [.lit 92 d]
def program : Cmd := block addr ;;ₚ lex (regs 8) (ptrs 62 94) (answer 0) (answer 1)

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

def key (x : Ctrl F P) : Lex P := ⟨x.value (x.index 62),x.value (x.index 62+1)⟩
def limit (x : Ctrl F P) : Lex P := ⟨x.value 8,x.value 9⟩

theorem run :
    ∃ y, Runs sc u program x y 9 ∧ y.index 92=(if limit x≤key x then 0 else 1) ∧
      (∀ i, i≠92 → i≠94 → y.index i=x.index i) ∧ y.value=x.value ∧ y.field=x.field ∧ y.result=x.result := by
  let a := after sc x addr
  have ptr : a.index 94=x.index 62+1 := by simp [a,addr,after,act,setI,put]
  have stable (i : Nat) (no : i≠94) : a.index i=x.index i := by simp [a,addr,after,act,setI,put,no]
  have f : read a (ptrs 62 94)=key x := by
    have v : a.value=x.value := rfl
    simp [PortChart.PriceBank.read,ptrs,Adr.atReg,key,v,ptr,stable 62 (by decide)]
  have g : read a (regs 8)=limit x := rfl
  let d := if limit x≤key x then 0 else 1
  let y := setI a 92 d
  have r : Runs sc u (lex (regs 8) (ptrs 62 94) (answer 0) (answer 1)) a y 7 := by
    by_cases h : limit x ≤ key x
    · have p : read a (regs 8)≤read a (ptrs 62 94) := by rwa [f,g]
      have ra := PortChart.PriceBank.yes (R:=answer 1) p
        (straight sc u a [.lit 92 0])
      simpa [answer,y,d,h,after,act] using ra
    · have p : ¬read a (regs 8)≤read a (ptrs 62 94) := by rwa [f,g]
      have ra := PortChart.PriceBank.no (L:=answer 0) p
        (straight sc u a [.lit 92 1])
      simpa [answer,y,d,h,after,act] using ra
  refine ⟨y,(straight sc u x addr).seq r,by simp [y,setI,put,d],?_,rfl,rfl,rfl⟩
  intro i h h'
  simp [y,setI,put,h,stable _ h']

#print axioms run
end PortIndexThresholdStrict
