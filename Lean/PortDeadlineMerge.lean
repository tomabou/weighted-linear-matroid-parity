import PortDeadlineTree
import PortPriceBankCore
/-! One physical tournament merge. An index word contains either zero or
the pointer to an immutable two-word absolute-key record on the weight tape.
Two child pointers and one destination are supplied in addr registers;
the command fetches both child pointers itself and tests true Lex values. -/
namespace PortDeadlineMerge
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
open Lean.Grind PortChart ParityCode ParityMachine
open PortChart.PriceBank (ptrs lex)
open ParityPrice (Lex)
open PortDeadlineTree (Entry choose)

def prep : List Atom :=
  [.lit 75 0,.get 79 77,.get 80 78,.mov 81 79,.inc 81,.mov 82 80,.inc 82]
def take (s : Nat) := block [.save 76 s]
def select : Cmd :=
  fork (.le 79 75) (take 80)
    (fork (.le 80 75) (take 79) (lex (ptrs 79 81) (ptrs 80 82) (take 79) (take 80)))
def program : Cmd := block prep ;;ₚ select

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [Std.IsLinearOrder P] {sc : Scalars P} {u : Input F P} {x : Ctrl F P}

def key (x : Ctrl F P) (p : Nat) : Lex P := ⟨x.value p,x.value (p+1)⟩
def cell (x : Ctrl F P) (p : Nat) : Option (Entry (Lex P)) :=
  if x.index p=0 then none else some (key x (x.index p),x.index p)
def id (e : Option (Entry (Lex P))) : Nat := (e.map Prod.snd).getD 0

structure Loaded (x y : Ctrl F P) : Prop where
  zero : y.index 75=0
  target : y.index 76=x.index 76
  left : y.index 79=x.index (x.index 77)
  right : y.index 80=x.index (x.index 78)
  auxL : y.index 81=y.index 79+1
  auxR : y.index 82=y.index 80+1
  vals : y.value=x.value
  field : y.field=x.field
  result : y.result=x.result
  keep : ∀ i, i<75 ∨ 82<i → y.index i=x.index i

theorem loaded (L : 100≤x.index 77) (R : 100≤x.index 78) :
    Loaded x (after sc x prep) := by
  have noL : x.index 77 ≠ 75 := by omega
  have noR : x.index 78 ≠ 75 := by omega
  have noR' : x.index 78 ≠ 79 := by omega
  refine ⟨?_,?_,?_,?_,?_,?_,rfl,rfl,rfl,?_⟩
  all_goals try intro i hi
  all_goals simp [prep,after,act,setI,put,noL,noR,noR']
  all_goals have h75 : i≠75 := by omega
  all_goals have h79 : i≠79 := by omega
  all_goals have h80 : i≠80 := by omega
  all_goals have h81 : i≠81 := by omega
  all_goals have h82 : i≠82 := by omega
  all_goals simp [h75,h79,h80,h81,h82]

theorem takeRun (s : Nat) :
    Runs sc u (take s) x (setI x (x.index 76) (x.index s)) 1 :=
  straight sc u x _

variable {y : Ctrl F P}
theorem selected (k : Loaded x y) :
    Runs sc u select y
      (setI y (x.index 76) (id (choose (cell x (x.index 77)) (cell x (x.index 78))))) 11 := by
  by_cases L : x.index (x.index 77)=0
  · have tx : test y (.le 79 75) := by simp [test,k.left,k.zero,L]
    have run := Runs.yes tx (takeRun (sc:=sc) (u:=u) (x:=y) 80)
      (fork (.le 80 75) (take 79) (lex (ptrs 79 81) (ptrs 80 82) (take 79) (take 80)))
    have eq : id (choose (cell x (x.index 77)) (cell x (x.index 78))) = y.index 80 := by
      simp [cell,L,choose,k.right]
      split <;> simp_all [id]
    rw [←eq,k.target] at run
    exact run.mono (by decide)
  have tx : ¬test y (.le 79 75) := by simp [test,k.left,k.zero,L]
  by_cases R : x.index (x.index 78)=0
  · have tz : test y (.le 80 75) := by simp [test,k.right,k.zero,R]
    have run := Runs.no tx (Runs.yes tz (takeRun (sc:=sc) (u:=u) (x:=y) 79)
      (lex (ptrs 79 81) (ptrs 80 82) (take 79) (take 80))) (take 80)
    simp [select,cell,L,R,choose,id,k.target,k.left] at run ⊢
    exact run.mono (by decide)
  have tz : ¬test y (.le 80 75) := by simp [test,k.right,k.zero,R]
  have vl : PortChart.PriceBank.read y (ptrs 79 81)=key x (x.index (x.index 77)) := by
    simp [PortChart.PriceBank.read,ptrs,Adr.atReg,key,k.vals,k.auxL,k.left]
  have vr : PortChart.PriceBank.read y (ptrs 80 82)=key x (x.index (x.index 78)) := by
    simp [PortChart.PriceBank.read,ptrs,Adr.atReg,key,k.vals,k.auxR,k.right]
  by_cases order : key x (x.index (x.index 77)) ≤ key x (x.index (x.index 78))
  · have ok : PortChart.PriceBank.read y (ptrs 79 81) ≤ PortChart.PriceBank.read y (ptrs 80 82) := by
      rw [vl,vr];exact order
    have run := Runs.no tx (Runs.no tz (PortChart.PriceBank.yes (R:=take 80) ok
      (takeRun (sc:=sc) (u:=u) (x:=y) 79)) (take 79)) (take 80)
    simp [select,cell,L,R,choose,id,k.target,k.left,order] at run ⊢
    exact run
  · have ok : ¬PortChart.PriceBank.read y (ptrs 79 81) ≤ PortChart.PriceBank.read y (ptrs 80 82) := by
      rw [vl,vr];exact order
    have run := Runs.no tx (Runs.no tz (PortChart.PriceBank.no (L:=take 79) ok
      (takeRun (sc:=sc) (u:=u) (x:=y) 80)) (take 79)) (take 80)
    simp [select,cell,L,R,choose,id,k.target,k.right,order] at run ⊢
    exact run

theorem physical (L : 100≤x.index 77) (R : 100≤x.index 78) :
    ∃ y, Runs sc u program x y 18 ∧ y.value=x.value ∧ y.field=x.field ∧ y.result=x.result ∧
      (100≤x.index 76 → y.index 75=0) ∧
      ∀ i, i<75 ∨ 82<i → y.index i =
        if i=x.index 76 then id (choose (cell x (x.index 77)) (cell x (x.index 78))) else x.index i := by
  let b := after sc x prep
  let w := id (choose (cell x (x.index 77)) (cell x (x.index 78)))
  have inv : Loaded x b := loaded L R
  refine ⟨setI b (x.index 76) w,(straight sc u x prep).seq (selected inv),
    inv.vals,inv.field,inv.result,?_,?_⟩
  · intro high
    have ne : (75:Nat)≠x.index 76 := by omega
    simpa [setI,put,ne] using inv.zero
  intro i lo
  simp [setI,put,inv.keep i lo,w]

#print axioms physical
end PortDeadlineMerge
