import PortLaunchPC
import PortOuterDebit
import BoardFast

/-! The decoder opens one concrete uncapped physical outer-scan
receipt. The store and its query history are unchanged. This does not
assert that the just-opened scan has run or that the board is closed;
either a scan or a zero-time discovery may be required next. -/
namespace PortLaunch
open Lean.Grind ParityCode ParityMachine ParityRectRun PortChart PortWeighted
  PortPrefix PortBill PortDispatchSteps
open TensorBlocks (Table)
open RollKernel (Recipe)
open PortBufferStart (blank)
open PortPivot (phase2)

variable {k : Nat} {a : Recipe .rect (2*k) (4*k+1)} {price : Cmd}
  {reject ret c deg : Nat} {rest back : Program}

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] {D : Job F P} {x y : Ctrl F P} {t : Table}
def initialLog (D : Job F P) : Book F P := blank (phase2 D.u D.d).M
def snapshot (t : Table) (D : Job F P) (z : Ctrl F P) :=
  PortOuterDebit.first ((desk D.u D.sc t z).task none)
def nextLog (t : Table) (D : Job F P) (z : Ctrl F P) :=
  PortOuterDebit.put (initialLog D) (snapshot t D z)

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

structure Received (t : Table) (price : Cmd) (D : Job F P) (v : Book F P)
    (z : Ctrl F P) : Prop where
  entered : Opened t price D z
  book : v = nextLog t D z

theorem Opened.axes (h : Opened t price D y) :
    PortLedger.UniqueIn (snapshot t D y).task.xs (List.range (physical D.u.n)) := by
  let z := jump y (addr (readyBody t price))
  have b := started (price:=price) (y:=z) (D:=D) (t:=t) rfl (h.codes.jump _).fresh
  refine ⟨h.valid.sparse.1,?_⟩
  change (desk D.u D.sc t z).shelf.axes ⊆ _
  rw [shelfRead b]
  simp only [ForestLine.Executable.Shelf.axes,ForestLine.Executable.Shelf.rows,
    ForestLine.Executable.Shelf.cols,List.append_nil]
  intro i hi
  exact List.mem_range.mpr (Nat.lt_of_lt_of_le
    (List.mem_range.mp ((partition D).mem_iff.mpr hi)) D.dim)

theorem Opened.log (h : Opened t price D y) :
    Certified D.u.m D.u.n (nextLog t D y) ∧ Extends (initialLog D) (nextLog t D y) ∧
    size (initialLog D) < size (nextLog t D y) := by
  obtain ⟨a,b,e⟩ := PortOuterDebit.entry D.u.m D.u.n (phase2 D.u D.d).M
    (snapshot t D y) h.axes
  exact ⟨a,b,Nat.lt_of_succ_le (Nat.le_of_eq e.symm)⟩

theorem beginPhase (a : Recipe .rect (2*k) (4*k+1)) (reject ret : Nat)
    (rest back : Program) (cap : 64 ≤ c) (deg : Nat) (h : Started a.tab price D x) :
    Certified D.u.m D.u.n (initialLog D) ∧ ∃ v,
      Certified D.u.m D.u.n v ∧ Extends (initialLog D) v ∧ size (initialLog D) < size v ∧
      Transition a ret (front a price reject (lead a.tab price ++ rest)) back D.sc D.u c deg
        (initialLog D) v (diff (spent D.u.n v) (spent D.u.n (initialLog D))) x
        (Received a.tab price D v) := by
  obtain ⟨z,i,r,lim,pc,ok⟩ := recovered a reject ret rest back h
  have u := opened pc ok
  obtain ⟨cert,ex,st⟩ := u.log
  exact ⟨h.saved,_,cert,ex,st,.host rfl rfl r
    (Nat.le_trans (show i ≤ 4096*D.u.n by omega) (PortOuterDebit.pay (snapshot a.tab D z)
      (phase2 D.u D.d).M D.positive cap deg (PortDispatchLedger.kernel a D.u.n))) ⟨u,rfl⟩⟩

#print axioms Opened.axes
#print axioms Opened.log
#print axioms beginPhase

end PortLaunch
