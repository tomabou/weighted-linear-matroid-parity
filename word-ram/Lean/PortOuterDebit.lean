import PortDispatchSteps

/-!
First external scan in a phase without a prior contraction. The snapshot
is an actual task on the then-current board, not a table-wide debit or a
rank edit. The initial no-bud convention marks positive endpoints as
permanent positive interiors; later snapshots must prove their own
counter progression. The first scan pays for a linear launch even if it
finds no candidate edge.
-/
namespace PortOuterDebit
open Lean.Grind PortPrefix PortBill PortLedger PortTrace
open PortBufferStart (blank idle)
open ParityPrice (Lex)
open FiveStore (Mat)
open FiveScanOuter (Snapshot)
open FiveScan (Task)
open PortFuel (prices)
open PhaseMachine (Bill)

variable {F P : Type} {m n c : Nat}

def first (task : Task Nat Nat (Lex P) F) : Snapshot Nat Nat (Lex P) F where
  task := task
  rank := fun i => if i∈task.xs then (if task.g.role i = .plus then 4 else 1) else 0
  present := by
    intro i
    by_cases live : i∈task.xs
    · by_cases pos : task.g.role i = .plus <;> simp [live,pos]
    simp [live]
  positive := by
    intro i live
    by_cases pos : task.g.role i = .plus <;> simp [live,pos]

def put (v : Book F P) (s : Snapshot Nat Nat (Lex P) F) : Book F P :=
  {v with log := {v.log with outer := v.log.outer++[s.task]}}

def record : Record :=
  {PortBufferStart.record with out := [⟨.idle,[],[],[]⟩]}

theorem valid (g : Nat) : Valid g record := by
  have b := PortBufferStart.valid g
  exact ⟨b.initial,b.final,b.lines,b.survives,b.old,b.once,b.discovered,b.promoted,
    True.intro,b.parents,b.localProgress,b.firstUnits,b.consumed,b.unary⟩

theorem more (v : Book F P) (s : Snapshot Nat Nat (Lex P) F) :
    Extends v (put v s) ∧ size (put v s)=size v+1 := by
  refine ⟨⟨rfl,List.prefix_refl _,List.prefix_refl _,⟨[s.task],rfl⟩,List.prefix_refl _⟩,?_⟩
  simp only [size,put,List.length_append,List.length_cons,List.length_nil]
  omega

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [DecidableEq P]

def schedule (m n : Nat) (M : Mat F) (s : Snapshot Nat Nat (Lex P) F)
    (axes : UniqueIn s.task.xs (List.range (physical n))) :
    Schedule (lines m n) (physical n) (put (blank M) s).log where
  record := record
  valid := valid _
  exchange := ⟨[],[]⟩
  exchangeOK := ⟨rfl,.nil,List.nil_subset _⟩
  edits := []
  editEq := rfl
  tickets := ⟨.nil,List.nil_subset _,.nil,List.nil_subset _⟩
  layout := True.intro
  searches := [idle _,idle _]
  eventEq := rfl
  indexed := by
    intro q h
    have eq : q=idle _ := by simpa using h
    subst q
    refine ⟨?_,.nil _⟩
    intro p hp
    change p ∈ [_] at hp
    obtain rfl := List.mem_singleton.mp hp
    exact ⟨⟨.nil,List.nil_subset _⟩,.nil⟩
  graftEq := rfl
  groups := []
  sweep := ⟨.nil,List.nil_subset _,by simp⟩
  query := ⟨[],List.Perm.refl _⟩
  out := [s]
  outEq := rfl
  outCalls := rfl
  outAxis := by
    intro a ha
    obtain rfl := List.mem_singleton.mp ha
    exact axes
  outLink := True.intro
  inside := []
  inEq := rfl
  inCalls := rfl
  inAxis := by simp
  inLink := True.intro

theorem entry (m n : Nat) (M : Mat F) (s : Snapshot Nat Nat (Lex P) F)
    (axes : UniqueIn s.task.xs (List.range (physical n))) :
    Certified m n (put (blank M) s) ∧ Extends (blank M) (put (blank M) s) ∧
    size (put (blank M) s)=size (blank (P:=P) M)+1 :=
  ⟨⟨⟨schedule m n M s axes⟩,FiveStore.initial M,rfl⟩,more _ _⟩

variable [Std.IsLinearOrder P] [OrderedAdd P]

omit [DecidableEq P] in
theorem debit (v : Book F P) (s : Snapshot Nat Nat (Lex P) F) (n : Nat) :
    diff (spent n (put v s)) (spent n v) =
      (⟨physical n+FiveScan.reads s.task,0,0,FiveIndexCost.allowance s.task⟩ : Bill) := by
  simp only [diff,spent,tab,invoice,visits,put,FiveScanCost.total,FiveIndexCost.paths,
    List.length_append,List.length_cons,List.length_nil,List.map_append,List.map_cons,
    List.map_nil,List.sum_append_nat,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.sub_self,Nat.mul_add,Nat.mul_one]
  congr 1 <;> omega

omit [DecidableEq P] in
theorem pay (s : Snapshot Nat Nat (Lex P) F) (M : Mat F) (hn : 0<n)
    (cap : 64≤c) (deg R : Nat) :
    4096*n ≤ cost (diff (spent n (put (blank M) s)) (spent n (blank (P:=P) M))) (prices n c deg R) := by
  rw [debit,PortFuel.scale]
  have high : 64≤PortAdaptive.factor c deg n :=
    Nat.le_trans cap (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  have width := Nat.le_mul_of_pos_right (physical n+FiveScan.reads s.task) (FiveBound.width_pos hn)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ high)
  simp only [cost,Bill.price,rent,Nat.zero_mul,Nat.add_zero]
  unfold physical at *
  omega

#print axioms first
#print axioms entry
#print axioms debit
#print axioms pay
end PortOuterDebit
