import SinglePortDriver
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-! A phase unfolds concrete microsteps with a decreasing finite-prefix
potential. The remaining obligation is to instantiate the local semantic
and potential lemmas for the actual scan/merge/rebuild implementations. -/
namespace PhaseMachine

structure Bill where
  scan : Nat
  factors : Nat
  rebuilds : Nat
  index : Nat
  deriving DecidableEq

def Bill.zero : Bill := ⟨0,0,0,0⟩
def Bill.add (a b : Bill) : Bill :=
  ⟨a.scan+b.scan,a.factors+b.factors,a.rebuilds+b.rebuilds,a.index+b.index⟩
def Bill.LE (a b : Bill) : Prop :=
  a.scan ≤ b.scan ∧ a.factors ≤ b.factors ∧ a.rebuilds ≤ b.rebuilds ∧ a.index ≤ b.index

def Bill.price (a : Bill) (scans rank mat idx : Nat) :=
  a.scan * scans + a.factors * rank + a.rebuilds * mat + a.index * idx

theorem Bill.mono {a b : Bill} (h : a.LE b) (scans rank mat idx : Nat) :
    a.price scans rank mat idx ≤ b.price scans rank mat idx :=
  Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ h.1)
      (Nat.mul_le_mul_right _ h.2.1)) (Nat.mul_le_mul_right _ h.2.2.1))
    (Nat.mul_le_mul_right _ h.2.2.2)

theorem Bill.zero_le (a : Bill) : Bill.zero.LE a :=
  ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩

theorem Bill.chain {a b c d : Bill} (h : (a.add b).LE d) (k : c.LE b) :
    (a.add c).LE d :=
  ⟨Nat.le_trans (Nat.add_le_add_left k.1 _) h.1,
   Nat.le_trans (Nat.add_le_add_left k.2.1 _) h.2.1,
   Nat.le_trans (Nat.add_le_add_left k.2.2.1 _) h.2.2.1,
   Nat.le_trans (Nat.add_le_add_left k.2.2.2 _) h.2.2.2⟩

inductive Action (S T : Type) where
  | broken
  | next (state : S) (bill : Bill)
  | done (output : T) (bill : Bill)

def run {S T : Type} (op : S → Action S T) : Nat → S → Option (T × Bill)
  | 0,_ => none
  | k+1,s =>
    match op s with
    | .broken => none
    | .done t b => some (t,b)
    | .next s' b => (run op k s').map (fun (t,c) => (t,b.add c))

section PrescribedRun
variable {S T : Type} (op : S → Action S T)
variable (I : S → Prop) (out : T → Prop) (fuel : S → Nat) (res : S → Bill)

structure Contract : Prop where
  advance : ∀ s, I s → match op s with
    | .broken => False
    | .done t b => out t ∧ b.LE (res s)
    | .next s' b => I s' ∧ fuel s' < fuel s ∧ (b.add (res s')).LE (res s)

theorem total (c : Contract op I out fuel res) {s : S} (ok : I s)
    {k : Nat} (enough : fuel s < k) :
    ∃ t b, run op k s = some (t,b) ∧ out t ∧ b.LE (res s) := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    have a := c.advance s ok
    cases e : op s with
    | broken => simp [e] at a
    | done t b =>
      rw [e] at a
      exact ⟨t,b,by simp [run,e],a⟩
    | next s' b =>
      rw [e] at a
      obtain ⟨t,w,r,o,lem⟩ := ih a.1 (by have := a.2.1; omega)
      exact ⟨t,b.add w,by simp [run,e,r],o,Bill.chain a.2.2 lem⟩

end PrescribedRun

section Link
open Lean.Grind ParityCode
variable {F P S T J : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
variable (d : SinglePortDriver.Driver F P S J)
variable (op : T → Action T S) (enter : S → T) (fuel : T → Nat)
variable (scan rank mat idx : Nat)

def install : SinglePortDriver.Driver F P S J :=
  { d with phase := fun s =>
      (run op (fuel (enter s)+1) (enter s)).map (fun (t,b) => (t,b.price scan rank mat idx)) }

variable (u : Input F P) (sc : Scalars P) (I : S → Prop) (K : S → T → Prop)
variable (res : T → Bill) (period : Nat)

structure Local : Prop where
  boot : u.m % 2 = 0 → I (SinglePortDriver.start d u) ∧
    d.sources (SinglePortDriver.start d u) = u.m
  entry : ∀ s, I s → 0 < d.sources s → K s (enter s) ∧
    (res (enter s)).price scan rank mat idx ≤ period
  body : ∀ s, I s → 0 < d.sources s →
    Contract op (K s) (fun t => I t ∧ d.sources s = d.sources t + 2) fuel res
  finish : ∀ s, I s → d.sources s = 0 →
    TerminalOddCheck.accept (SinglePortStart.augmented u) u.rows
      (SinglePortStart.ordinary u ++ SinglePortStart.units u) (SinglePortStart.fullCost u sc)
      (d.basis s) (d.certificate s) = true

omit [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] in
theorem bridge (h : Local d op enter fuel scan rank mat idx u sc I K res period) :
    SinglePortDriver.Local (install d op enter fuel scan rank mat idx) u sc I period := by
  refine ⟨h.boot,?_,h.finish⟩
  intro s inv pos
  obtain ⟨entry,lim⟩ := h.entry s inv pos
  obtain ⟨t,w,ret,ok,bill⟩ := total op (K s)
      (fun t => I t ∧ d.sources s = d.sources t + 2) fuel res
      (h.body s inv pos) entry (Nat.lt_succ_self _)
  exact ⟨t,_,by simp [install,ret],ok.1,ok.2,Nat.le_trans (Bill.mono bill _ _ _ _) lim⟩

end Link

#print axioms Bill.mono
#print axioms total
#print axioms bridge

end PhaseMachine
