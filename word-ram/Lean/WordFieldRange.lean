import WordFieldArena
/-! The native mixed CPU itself has a uniform ix-tape growth bound,
even for arbitrary branching, price commands and indirect writes. -/
namespace WordRAM.FieldCPU
open Ordinary Native ParityCode Lean.Grind ParityRectRun
open Address (price static Bounded)
open RollCode (pack Tape)
set_option maxHeartbeats 2000000
set_option maxRecDepth 6800
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  {b f n j k pc : Nat} {sc : Scalars P} {u : Input F P}
  {C : Codec F f} {H : File b} {weights : Ix b→ Word b}
  {x y z : Ctrl F P} {q : List Code} {o : Out b f}
open StencilRelink (Buffer Frame)
open FiveStore (Store Op)
open FiveStoreBudget (tick credit adds forced)
open FiveBill (cells touches)
open RollKernel (Recipe)
open PortBill (physical)
open FiveBound (width)
variable {X Y : Tape F} {N w m D ret : Nat} {S T : FiveStore.Store F} {op : Op F}
  {front back : List Code} {a : Recipe .rect (2*k) (4*k+1)}

namespace Arena
variable {σ τ : State b f} {s t : Machine b f} {I : InputROM b f}

def Low (σ : State b f) (n : Nat) := ∀ i, (σ.ix i).val≤n

theorem Low.more (p : Low σ n) (k : Nat) : Low σ (n+k) :=
  fun i=>Nat.le_trans (p i) (Nat.le_add_right _ _)

theorem Low.write (p : Low σ n) (a : Adr) {j : Nat} (m : j≤n+1) : Low (si σ a j) (n+1) := by
  intro i
  unfold si;dsimp only [ParityMachine.put];split
  · exact Nat.le_trans (Nat.mod_le ..) m
  exact p.more 1 i

theorem ordinaryBound (p : Low σ n) {a : Inst} (lit : Address.span (plain (.ordinary a))≤n)
    (go : dispatch C I.data σ a=.step τ) : Low τ (n+1) := by
  cases a <;> simp only [dispatch] at go
  all_goals repeat first | contradiction | split at go
  all_goals cases go
  all_goals first | exact p.more 1 | apply p.write
  · simp only [plain,price,Address.span,ite_false,Bool.false_eq_true] at lit;omega
  · exact p.more 1 _
  · exact Nat.succ_le_succ (p _)
  exact Nat.le_trans (Nat.sub_le ..) (p.more 1 _)

theorem boundOne {op : Code} {o : Out b f} (p : Low σ n)
    (lit : Address.span (plain op)≤n)
    (step : Do C I σ H op o j) (eq : o=.step t) : Low t.cpu (n+j) := by
  cases step with
  | core a =>
    cases h : dispatch C I.data σ a with
    | step τ =>
      rw [h] at eq;cases eq
      exact ordinaryBound p lit h
    | finish | abort => rw [h] at eq;contradiction
  | branch =>
    unfold chosen at eq;split at eq <;> cases eq <;> exact p.more _
  | _ => cases eq;exact p.more _

theorem edge (p : Low s.cpu n) (lit : static (erase q)≤n)
    (go : Native.Tick C I q s (.step t) j) : Low t.cpu (n+j) := by
  have l:=Address.static_ok (erase q) s.cpu.pc.val
  rw [erased] at l
  exact boundOne p (Nat.le_trans l lit) go rfl

theorem path (p : Low s.cpu n) (lit : static (erase q)≤n)
    (go : Native.Run C I q s o j) (eq : o=.step t) : Low t.cpu (n+j) := by
  induction go generalizing n with
  | one op => rw [eq] at op;exact edge p lit op
  | more op _ ih =>
    rw [←Nat.add_assoc]
    exact ih (edge p lit op) (Nat.le_trans lit (Nat.le_add_right _ _)) eq

theorem bound (p : Low s.cpu n) (lit : static (erase q)≤n)
    (go : Native.Run C I q s (.step t) j) : Low t.cpu (n+j) := path p lit go rfl

theorem init (pre : Start q u (pack x X pc) n) :
    Low (lower b C (pack x X pc)) n :=
  fun i=>Nat.le_trans (Nat.mod_le ..) (pre.moves.2 i.val)

#print axioms bound
end Arena
end WordRAM.FieldCPU
