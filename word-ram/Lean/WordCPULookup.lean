import WordCPUProbe
import WordAuditStable

/-! One stable plus index per event, not one sort per lookup. Comparison
counts include failed searches and both queried roles. The oracle-free
field scan is in WordCPUProbe. This module does not charge a scalar price
comparison as a native instruction or supply layouts for the sorted index. -/
namespace WordRAM.Native.Lookup
open Lean.Grind ParityCode ForestLine.Executable ParityGuard ParityPrice WordAudit
variable {F P : Type} [IntModule P] [LE P] [DecidableLE P] [Std.IsLinearOrder P]
  [DecidableEq P] {d : Nat} {a : Desk F P}

def build (a : Desk F P) (d : Nat) :=
  sort (compareBy a.s.g.h) d (a.domain .plus)

def lookup (a : Desk F P) (d : Nat) (keys : List Nat) (j : Nat) :=
  seek a.s.g.h (-a.s.g.h j) d keys

def select (a : Desk F P) (d : Nat) (keys : List Nat) (j : Nat) :
    Option (Nat × Nat) × Nat :=
  let r := lookup a d keys j
  (r.1.bind (fun i => if a.s.g.block i = a.s.g.block j then none else some (i,j)),r.2)

def generate (a : Desk F P) (d : Nat) (keys : List Nat) :
    List Nat → List (Nat × Nat) × Nat
  | [] => ([],0)
  | j::js =>
    let r := select a d keys j
    let t := generate a d keys js
    (match r.1 with | none => t.1 | some e => e::t.1,r.2+t.2)

structure Batch where
  plus : List (Nat × Nat)
  idle : List (Nat × Nat)
  sorting : Nat
  queries : Nat

def candidates (a : Desk F P) (d : Nat) : Batch :=
  let p := build a d
  let q := generate a d p.1 (a.domain .plus)
  let r := generate a d p.1 (a.domain .idle)
  ⟨q.1,r.1,p.2,q.2+r.2⟩

omit [IntModule P] [DecidableEq P] [LE P] [DecidableLE P] [Std.IsLinearOrder P] in
theorem role_cost (a : Desk F P) :
    (a.domain .plus).length + (a.domain .idle).length ≤ a.shelf.axes.length := by
  unfold Desk.domain
  induction a.shelf.axes with
  | nil => simp
  | cons j js ih => cases h : a.s.g.role j <;> simp [h] <;> omega

omit [LE P] [DecidableLE P] [Std.IsLinearOrder P] in
theorem find_plus (a : Desk F P) (j : Nat) :
    (a.domain .plus).find? (matchKey a.s.g.h (-a.s.g.h j)) = a.sender j := by
  change _ = a.shelf.axes.find? (fun i => decide (a.s.g.role i = .plus ∧ a.s.g.h i = -a.s.g.h j))
  unfold Desk.domain
  induction a.shelf.axes with
  | nil => rfl
  | cons i l ih =>
    by_cases e : a.s.g.role i = .plus
    · simp [List.find?_cons,e,matchKey] at *
    simp [e,ih]

theorem lookup_ok (fit : a.shelf.axes.length ≤ 2^d) (j : Nat) :
    (lookup a d (build a d).1 j).1 = a.sender j ∧
    (lookup a d (build a d).1 j).2 ≤ d+1 := by
  have lim : (a.domain .plus).length ≤ 2^d := Nat.le_trans (List.length_filter_le _ a.shelf.axes) fit
  have e := stable a.s.g.h (-a.s.g.h j) d (a.domain .plus) lim
  exact ⟨e.1.trans (find_plus a j),e.2.2⟩

theorem select_ok (fit : a.shelf.axes.length ≤ 2^d) (j : Nat) :
    (select a d (build a d).1 j).1 = a.pick j ∧
    (select a d (build a d).1 j).2 ≤ d+1 := by
  obtain ⟨e,h⟩ := lookup_ok fit j
  refine ⟨?_,h⟩
  simp only [select,e,Desk.pick]
  cases a.sender j with
  | none => rfl
  | some i => by_cases eq : a.s.g.block i = a.s.g.block j <;> simp [eq]

theorem generate_ok (fit : a.shelf.axes.length ≤ 2^d) (js : List Nat) :
    (generate a d (build a d).1 js).1 = js.filterMap a.pick ∧
    (generate a d (build a d).1 js).2 ≤ js.length*(d+1) := by
  induction js with
  | nil => exact ⟨rfl,Nat.zero_le _⟩
  | cons j js ih =>
    obtain ⟨e,h⟩ := select_ok fit j
    simp only [generate,e,ih.1,List.filterMap_cons,List.length_cons,Nat.succ_mul]
    constructor
    · cases a.pick j <;> rfl
    omega

theorem candidates_ok (fit : a.shelf.axes.length ≤ 2^d) :
    (candidates a d).plus = a.queries .plus ∧ (candidates a d).idle = a.queries .idle ∧
    (candidates a d).sorting ≤ a.shelf.axes.length*d ∧
    (candidates a d).queries ≤ a.shelf.axes.length*(d+1) := by
  have le := role_cost a
  have fit' : (a.domain .plus).length ≤ a.shelf.axes.length := by omega
  have p := orderBy a.s.g.h d (a.domain .plus) (Nat.le_trans fit' fit)
  have q := generate_ok fit (a.domain .plus)
  have r := generate_ok fit (a.domain .idle)
  refine ⟨q.1,r.1,Nat.le_trans p.2.2 (Nat.mul_le_mul_right _ fit'),?_⟩
  exact Nat.le_trans (Nat.add_le_add q.2 r.2) (by rw [← Nat.add_mul];exact Nat.mul_le_mul_right _ le)

open Probe Ordinary
variable [Field F] [DecidableEq F]
  {b f pc hit miss base : Nat} {C : Codec F f} {σ : State b f}
  {prog : List Code}

def rows (v : Batch) (r : Role) :=
  if r = .plus then v.plus else v.idle

theorem fields (fit : a.shelf.axes.length ≤ 2^d)
    (L : Layout b pc hit miss prog) (I : InputROM b f) (H : File b)
    (r : Role) (live : r = .plus ∨ r = .idle)
    (t : Tape C σ a base (rows (candidates a d) r)) (atPc : σ.pc.val = pc) :
    ∃ τ p, Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) p ∧
      p ≤ 7*(rows (candidates a d) r).length+1 ∧ Clean σ τ ∧
      (a.probe r = none → τ.pc.val = miss) ∧
      (∀ q, a.probe r = some q → τ.pc.val = hit ∧
        ∃ i, (rows (candidates a d) r)[i]? = some q ∧ index τ 4 = base+i ∧
          slot τ 5 = slot σ (base+i)) := by
  have eq : rows (candidates a d) r = a.queries r := by
    rcases live with rfl|rfl
    · exact (candidates_ok fit).1
    exact (candidates_ok fit).2.1
  rw [eq] at t ⊢
  exact Probe.probe L I H r t atPc

#print axioms fields
#print axioms candidates_ok
end WordRAM.Native.Lookup
