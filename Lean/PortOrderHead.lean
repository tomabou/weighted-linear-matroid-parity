import PortOrderMachine
/-! Recover all metadata from the installed index words. -/
namespace PortOrder
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read
open PortChart.Replay (hop hopRun jumped)
open PortPivot (phase2 lead trail)
open PortBill (physical)
open PortLaunch.Records (base ptr)
open TensorBlocks (Table)
open StencilPort (header)
open PortScanArena (Arena)
open ParityPriceDigits (count)
open PortRoster (Slot)
open ParityGuard (Role)
open ForestLine.Executable (Desk)
open FiveScanIndex (Tree items depth)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortZero (lanes audience root)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6700
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
    {i j k l n m h b d s p q N R : Nat}

open PortChart.Replay (Untouched)
open PortFreshBank (Space)
open PortRole (bank Words)
open PortClockShift (code)
open PortRecordBank (top)

def room (n R : Nat) := R+272*physical n

structure Quiet (x y : Ctrl F P) : Prop where
  keep : ∀ i, i<10 ∨ (22≤i ∧ i≤35) ∨ 96<i → y.index i=x.index i
  val : y.value=x.value
  field : ∀ i, 3≤i → y.field i=x.field i
  res : y.result=x.result

theorem Quiet.self (x : Ctrl F P) : Quiet x x := ⟨fun _ _=>rfl,rfl,fun _ _=>rfl,rfl⟩
theorem Quiet.trans (a : Quiet x y) (b : Quiet y z) : Quiet x z :=
  ⟨fun _ i=>(b.keep _ i).trans (a.keep _ i),b.val.trans a.val,
    fun _ i=>(b.field _ i).trans (a.field _ i),b.res.trans a.res⟩

theorem Quiet.set (a : Quiet x y) (n : Nat) (ok : 10≤i ∧ i≤96 ∧ (i<22 ∨ 35<i)) :
    Quiet x (setI y i n) :=
  ⟨fun _ m=>(set_ne _ _ (by omega)).trans (a.keep _ m),a.val,a.field,a.res⟩

def aim (t : Table) : List Word := [.lit 39 (header t+10),.plus 39 1 12]
def gather : List Atom := [.get 40 39,.inc 39,.get 41 39,.inc 39,.get 42 39,.inc 39,
    .get 43 39,.inc 39,.get 44 39,.inc 39,.get 45 39]

def enter (t : Table) := PortRole.recover t ;;ₚ commands (aim t) ;;ₚ block gather

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {D : Job F P} {a : Desk F P} {trees : Trees}

structure Facts (t : Table) (D : Job F P) (R : Nat) (x : Ctrl F P) : Prop where
  dim : x.index 1=D.N
  root : x.index 36=R
  address : x.index 39=archive t D.u.n+5
  pairs : x.index 40=D.u.g
  count : x.index 41=ParityPriceDigits.count D.u
  line : x.index 42=D.d.line
  first : x.index 43=D.d.top
  second : x.index 44=D.d.mate
  size : x.index 45=D.u.m

theorem pulled (sc : Scalars P) (wide : 128≤header t)
    (m : Manifest t D.u D.d x) (pos : x.index 39=archive t D.u.n)
    (dim : x.index 1=D.N) (root : x.index 36=R) :
    Quiet x (after sc x gather) ∧ Facts t D R (after sc x gather) := by
  constructor
  · simp only [after,gather,act]
    repeat' apply Quiet.set (ok:=by decide)
    exact Quiet.self _
  have later : 100≤x.index 39 := by rw [pos];unfold archive;omega
  refine ⟨dim,root,?_,?_,?_,?_,?_,?_,?_⟩
  · change x.index 39+5=_;rw [pos]
  · change x.index (x.index 39)=_;rw [pos,m.width]
  · simp [gather,after,act,setI,put,show x.index 39≠39 by omega,show x.index 39≠38 by omega]
    change x.index (x.index 39+1)=_
    rw [pos,m.pairs]
  · simp [gather,after,act,setI,put,show x.index 39≠39 by omega,show x.index 39≠38 by omega,show x.index 39≠37 by omega]
    change x.index (x.index 39+2)=_
    rw [pos,m.line]
  · simp [gather,after,act,setI,put,show x.index 39≠39 by omega,show x.index 39≠38 by omega,show x.index 39≠37 by omega,show x.index 39≠36 by omega]
    change x.index (x.index 39+3)=_
    rw [pos,m.top]
  · simp [gather,after,act,setI,put,show x.index 39≠39 by omega,show x.index 39≠38 by omega,show x.index 39≠37 by omega,show x.index 39≠36 by omega,show x.index 39≠35 by omega]
    change x.index (x.index 39+4)=_
    rw [pos,m.mate]
  · simp [gather,after,act,setI,put,show x.index 39≠39 by omega,show x.index 39≠38 by omega,show x.index 39≠37 by omega,show x.index 39≠36 by omega,show x.index 39≠35 by omega,show x.index 39≠34 by omega]
    change x.index (x.index 39+5)=_
    rw [pos,m.rank]

#print axioms pulled
end PortOrder
