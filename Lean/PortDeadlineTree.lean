import Lean
/-! A complete indexed tournament. Each leaf holds one absolute deadline.
A missing deadline loses to every real one. The update explicitly charges
one comparison at each level (even in the branches that skip comparison).
Internal nodes keep the winning key *and slot*, without a search to recover it. -/
namespace PortDeadlineTree
open Lean.Grind
set_option linter.unusedSectionVars false

variable {Q : Type} [LE Q] [DecidableLE Q] [Std.IsLinearOrder Q]

abbrev Entry (Q : Type) := Q × Nat

def beats (a b : Entry Q) : Prop := a.1 ≤ b.1

def choose : Option (Entry Q) → Option (Entry Q) → Option (Entry Q)
  | none, b => b
  | a, none => a
  | some a, some b => if a.1 ≤ b.1 then some a else some b

def Good (a : Option (Entry Q)) (b : Entry Q) : Prop :=
  ∃ x, a = some x ∧ beats x b

theorem choose_left {a b : Option (Entry Q)} {x : Entry Q} (h : Good a x) :
    Good (choose a b) x := by
  obtain ⟨u, rfl, hu⟩ := h
  cases b with
  | none => exact ⟨u,rfl,hu⟩
  | some v =>
    change Good (if u.1 ≤ v.1 then some u else some v) x
    split
    · exact ⟨u,rfl,hu⟩
    · rename_i no
      have yes : v.1 ≤ u.1 := by grind
      exact ⟨v,rfl,by unfold beats at *; grind⟩

theorem choose_right {a b : Option (Entry Q)} {x : Entry Q} (h : Good b x) :
    Good (choose a b) x := by
  obtain ⟨u, rfl, hu⟩ := h
  cases a with
  | none => exact ⟨u,rfl,hu⟩
  | some v =>
    change Good (if v.1 ≤ u.1 then some v else some u) x
    split
    · rename_i yes
      exact ⟨v,rfl,by unfold beats at *; grind⟩
    · exact ⟨u,rfl,hu⟩

theorem choose_mem {a b : Option (Entry Q)} {x : Entry Q}
    (h : choose a b = some x) : a = some x ∨ b = some x := by
  cases a <;> cases b <;> simp_all [choose]
  split at h <;> simp_all

inductive Tree (Q : Type) : Nat → Type where
  | leaf (x : Option (Entry Q)) : Tree Q 0
  | fork {d} (best : Option (Entry Q)) (left right : Tree Q d) : Tree Q (d+1)

def Tree.best : Tree Q d → Option (Entry Q)
  | .leaf x | .fork x _ _ => x

def Tree.Valid : Tree Q d → Prop
  | .leaf _ => True
  | .fork x a b => x = choose a.best b.best ∧ a.Valid ∧ b.Valid

inductive Route : Nat → Type where
  | here : Route 0
  | left : Route d → Route (d+1)
  | right : Route d → Route (d+1)
deriving DecidableEq

def Tree.at : Tree Q d → Route d → Option (Entry Q)
  | .leaf x, .here => x
  | .fork _ a _, .left p => a.at p
  | .fork _ _ b, .right p => b.at p

def Tree.set : Tree Q d → Route d → Option (Entry Q) → Tree Q d × Nat
  | .leaf _, .here, x => (.leaf x,0)
  | .fork _ a b, .left p, x =>
    let (a',s) := a.set p x
    (.fork (choose a'.best b.best) a' b, s+1)
  | .fork _ a b, .right p, x =>
    let (b',s) := b.set p x
    (.fork (choose a.best b'.best) a b', s+1)

theorem Tree.set_cost (t : Tree Q d) (p : Route d) (x) : (t.set p x).2=d := by
  induction t with
  | leaf => cases p; rfl
  | fork _ _ _ ia ib =>
    cases p with
    | left p => simp [Tree.set,ia]
    | right p => simp [Tree.set,ib]

theorem Tree.set_valid (t : Tree Q d) (p : Route d) (x) (h : t.Valid) :
    (t.set p x).1.Valid := by
  induction t with
  | leaf => cases p; trivial
  | fork v a b ia ib =>
    obtain ⟨_,ha,hb⟩ := h
    cases p with
    | left p => exact ⟨rfl,ia p ha,hb⟩
    | right p => exact ⟨rfl,ha,ib p hb⟩

/-! A key rewrite can invalidate old winner values on its own root path.
Only the sibling subtrees must be valid before replay repairs that path. -/
def Tree.Prepared : Tree Q d → Route d → Prop
  | .leaf _, .here => True
  | .fork _ a b, .left p => a.Prepared p ∧ b.Valid
  | .fork _ a b, .right p => a.Valid ∧ b.Prepared p

theorem Tree.prepare (t : Tree Q d) (p : Route d) (h : t.Valid) : t.Prepared p := by
  induction t with
  | leaf => cases p; trivial
  | fork v a b ia ib =>
    obtain ⟨_,ha,hb⟩ := h
    cases p with
    | left p => exact ⟨ia p ha,hb⟩
    | right p => exact ⟨ha,ib p hb⟩

theorem Tree.repair_valid (t : Tree Q d) (p : Route d) (x) (h : t.Prepared p) :
    (t.set p x).1.Valid := by
  induction t with
  | leaf => cases p; trivial
  | fork v a b ia ib =>
    cases p with
    | left p => exact ⟨rfl,ia p h.1,h.2⟩
    | right p => exact ⟨rfl,h.1,ib p h.2⟩

theorem Tree.set_at (t : Tree Q d) (p q : Route d) (x) :
    (t.set p x).1.at q = if p=q then x else t.at q := by
  induction t with
  | leaf => cases p; cases q; rfl
  | fork v a b ia ib =>
    cases p <;> cases q
    · simp [Tree.set,Tree.at,ia]
    · simp [Tree.set,Tree.at]
    · simp [Tree.set,Tree.at]
    · simp [Tree.set,Tree.at,ib]

theorem Tree.best_good (t : Tree Q d) (h : t.Valid) {x : Entry Q}
    (p : Route d) (live : t.at p = some x) : Good t.best x := by
  induction t with
  | leaf v =>
    cases p
    exact ⟨x,live,by unfold beats; grind⟩
  | fork v a b ia ib =>
    obtain ⟨winner,ha,hb⟩ := h
    change Good v x
    rw [winner]
    cases p with
    | left p => exact choose_left (ia ha p live)
    | right p => exact choose_right (ib hb p live)

theorem Tree.best_present (t : Tree Q d) (h : t.Valid) {x : Entry Q}
    (found : t.best = some x) : ∃ p, t.at p = some x := by
  induction t with
  | leaf => exact ⟨.here,found⟩
  | fork v a b ia ib =>
    obtain ⟨winner,ha,hb⟩ := h
    change v = some x at found
    rw [winner] at found
    obtain p | p := choose_mem found
    · obtain ⟨r,hr⟩ := ia ha p
      exact ⟨.left r,hr⟩
    · obtain ⟨r,hr⟩ := ib hb p
      exact ⟨.right r,hr⟩

def Tree.empty (Q : Type) : (d : Nat) → Tree Q d
  | 0 => .leaf none
  | d+1 => let t := empty Q d; .fork none t t

theorem Tree.empty_best (d : Nat) : (Tree.empty Q d).best = none := by
  cases d <;> rfl

theorem Tree.empty_valid (d : Nat) : (Tree.empty Q d).Valid := by
  induction d with
  | zero => trivial
  | succ _ ih => exact ⟨by simp [Tree.empty_best,choose],ih,ih⟩

theorem Tree.empty_at (p : Route d) : (Tree.empty Q d).at p = none := by
  induction p with
  | here => rfl
  | left _ ih | right _ ih => exact ih

#print axioms Tree.repair_valid
#print axioms Tree.set_cost
#print axioms Tree.set_valid
#print axioms Tree.set_at
#print axioms Tree.best_good
#print axioms Tree.best_present
end PortDeadlineTree
