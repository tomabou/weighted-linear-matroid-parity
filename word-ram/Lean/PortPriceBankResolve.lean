import PortPriceBankCore
import PortPriceBankScratch
import PortPriceBankSpec

/-! Resolve the anchor pointer of one ordinary pair from the actual
gate/kind directory. All indexed metadata above the scratch block and
the old public registers are preserved. -/
namespace PortChart.PriceBank
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
open Lean.Grind PortChart PortController PortPivot PortEvent ParityCode ParityMachine
open ParityPrice (Lex)
open ParityPriceDigits (count)

def fetch : List Atom := [.get 74 60,.get 62 61]
def anchor : List Word := [.copy 58 44,.add 58 74,.add 58 74,.copy 59 58,.inc 59]
def resolve := block fetch ;;ₚ plan anchor

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {x : Ctrl F P} (D : Job F P)

structure Sources (x : Ctrl F P) : Prop where
  clock : read x (regs 0)=eventTime D
  zero : x.value 4=0
  old : ∀ i, 16≤i → i<D.bank → x.value i=D.x.value i
  regs : MapRegs D x
  gate : ∀ j < count D.u, x.index (D.coef+j)=PortPivot.gate D.u j
  kind : ∀ j < count D.u, x.index (D.coef+count D.u+j)=D.kind j

theorem addressRange (j : Nat) (h : j<grand D.u) :
    16≤slot j ∧ slot j+1<D.bank := by
  have a := totalColumns D.u D.even
  have b := D.dim
  unfold slot Job.bank
  omega

theorem gateBound (j : Nat) : gate D.u j < D.u.m := by
  unfold gate
  cases e : sender D.u j with
  | none => exact D.legal.1
  | some a => exact (sender_some e).row

structure Pointers (x : Ctrl F P) (j : Nat) : Prop where
  current : x.index 51=j
  a0 : x.index 52=slot j
  a1 : x.index 53=slot j+1
  gptr : x.index 60=D.coef+j
  kptr : x.index 61=D.coef+count D.u+j
  flip : x.index 64=2

theorem resolveRun {j : Nat} (s : Sources D x) (p : Pointers D x j) (hj : j<count D.u) :
    ∃ y, Runs D.sc D.u resolve x y (8*D.u.m+11) ∧
      y.index 58=slot (count D.u+gate D.u j) ∧
      y.index 59=slot (count D.u+gate D.u j)+1 ∧
      y.index 62=D.kind j ∧
      y.field=x.field ∧ y.value=x.value ∧ y.result=x.result ∧
      ∀ i, (i<58 ∨ i=60 ∨ i=61 ∨ i=63 ∨ i=64 ∨ i=72 ∨ i=73 ∨ 100≤i) →
        y.index i=x.index i := by
  let z := after D.sc x fetch
  let y := done z anchor
  have gate' : z.index 74=gate D.u j := by
    have h := s.gate j hj
    simpa [z,fetch,after,act,setI,put,p.gptr] using h
  have kind' : z.index 62=D.kind j := by
    have ne : D.coef+count D.u+j≠74 := by unfold Job.coef;omega
    simpa [z,fetch,after,act,setI,put,p.kptr,ne] using s.kind j hj
  have base : z.index 44=slot (count D.u) := by simpa [z,fetch,after,act,setI,put] using s.regs.startSlot
  have e := gateBound D j
  have run := (straight D.sc D.u x fetch).seq (planRun D.sc D.u z anchor (by decide))
  have c : bill z anchor ≤ 8*D.u.m+9 := by
    simp only [anchor,bill,Word.fee,Word.write,done,PortChart.added,PortChart.key,gate',
      Nat.reduceEqDiff,ite_false,ite_true]
    omega
  refine ⟨y,run.mono (by change fetch.length+bill z anchor≤_; simp [fetch];omega),
    ?_,?_,?_,(unchanged z anchor).1,(unchanged z anchor).2.1,(unchanged z anchor).2.2,?_⟩
  · simp only [y,anchor,done,Word.write,PortChart.added,PortChart.key,gate',base,slot,
      Nat.reduceEqDiff,ite_false,ite_true]
    omega
  · simp only [y,anchor,done,Word.write,PortChart.added,PortChart.key,gate',base,slot,
      Nat.reduceEqDiff,ite_false,ite_true]
    omega
  · simpa [y,anchor,done,Word.write,PortChart.added,PortChart.key] using kind'
  · intro i hi
    simp only [y,anchor,done,Word.write,PortChart.added,PortChart.key,fetch,z,after,act,setI,put,
      ite_eq_right (show i≠58 by omega),ite_eq_right (show i≠59 by omega),ite_eq_right (show i≠62 by omega),
      ite_eq_right (show i≠74 by omega),ite_eq_right (show i≠99 by omega)]

#print axioms resolveRun
end PortChart.PriceBank
