import PortSignFrame

/-! One raw signed endpoint update: subtract exactly the crossing charge. -/
namespace PortSignInstall
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open TensorBlocks (Table)
open PortGauge.Deck (value)
open PortGauge.Cache (raw)
open PortChart.Replay (Untouched hop hopRun jumped)
open ParityPrice (Lex)
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
set_option linter.unusedSectionVars false

variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
  {i j k l m n r q d p A B C D E H J K L M N R S T U V W X Y Z : Nat}
  {g : Nat→Nat} {s : Nat→Bool} {f : Nat→Lex P} {ks ys xs : List Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {sc : Scalars P} {w : Lex P}

def debit := block [.subW (.ptr 30) (.ptr 30) (.ptr 35),.inc 30,
    .subW (.ptr 30) (.ptr 30) (.ptr 36),.dec 30]

structure Cell (x y : Ctrl F P) (d : Nat) (w : Lex P) : Prop where
  keep : ∀i,i<31 ∨ 33<i → y.index i=x.index i
  val : ∀i,i<d ∨ d+2≤i → y.value i=x.value i
  field : y.field=x.field
  res : y.result=x.result
  eq : value y d=value x d-w

theorem debitRun (sc : Scalars P) (u : Input F P)
    (dst : x.index 30=d) (lo : x.index 35=q) (hi : x.index 36=q+1)
    (clear : q+2≤d) :
    ∃y,Runs sc u debit x y 4 ∧ Cell x y d (value x q) := by
  let ls : List Atom := [.subW (.ptr 30) (.ptr 30) (.ptr 35),.inc 30,
    .subW (.ptr 30) (.ptr 30) (.ptr 36),.dec 30]
  let y := after sc x ls
  refine ⟨y,straight sc u x ls,?_,?_,rfl,rfl,?_⟩
  · intro j _
    by_cases e : j=30
    · subst j; rfl
    simp [y,ls,after,act,setI,setV,put,e]
  · intro j h
    simp [y,ls,after,act,setI,setV,Adr.atReg,put,dst,show j≠d by omega,show j≠d+1 by omega]
  simp [value,y,ls,after,act,setI,setV,Adr.atReg,put,dst,lo,hi,show q+1≠d by omega]
  rfl

def probe := block [.get 31 28,.get 32 29,.get 33 32]
def adjust := probe ;;ₚ equal 31 33 (block []) debit

theorem adjustRun (sc : Scalars P) (u : Input F P)
    (dst : x.index 30=d) (lo : x.index 35=q) (hi : x.index 36=q+1)
    (clear : q+2≤d) (start : 49≤T) (i₀ : x.index 28=T+i)
    (i₁ : x.index 29=T+N+i) (link : x.index (T+N+i)=T+r)
    (a : x.index (T+i)=(s i).toNat) (b : x.index (T+r)=(s r).toNat) :
    ∃y,Runs sc u adjust x y 10 ∧
      Cell x y d (if s i=s r then 0 else value x q) := by
  let z := after sc x [.get 31 28,.get 32 29,.get 33 32]
  have p : Runs sc u probe x z 3 := straight sc u x _
  have k : ∀i,i<31 ∨ 33<i → z.index i=x.index i := by
    intro j e; simp only [z,after,act];repeat rw [set_ne _ _ (by omega)]
  have left : z.index 31=(s i).toNat := by
    simp [z,after,act,setI,put,i₀,a]
  have right : z.index 33=(s r).toNat := by
    simp [z,after,act,setI,put,i₁,show T+N+i≠31 by omega,link,
      show T+r≠31 by omega,show T+r≠32 by omega,b]
  have iff' : z.index 31=z.index 33 ↔ s i=s r := by
    rw [left,right];cases s i <;> cases s r <;> decide
  by_cases h : s i=s r
  · rw [ite_eq_left h]
    have ok : Runs sc u (block []) z z 0 := straight sc u z []
    refine ⟨z,(p.seq (Runs.eq (iff'.mpr h) ok debit)).mono (by decide),k,fun _ _=>rfl,rfl,rfl,?_⟩
    change value x d=value x d-0
    grind
  rw [ite_eq_right h]
  obtain ⟨y,e,c⟩ := debitRun sc u ((k 30 (by decide)).trans dst)
    ((k 35 (by decide)).trans lo) ((k 36 (by decide)).trans hi) clear
  exact ⟨y,(p.seq (Runs.ne (mt iff'.mp h) e (block []))).mono (by decide),
    fun j m=>(c.keep j m).trans (k j m),c.val,c.field,c.res,c.eq⟩

#print axioms debitRun
#print axioms adjustRun

end PortSignInstall
