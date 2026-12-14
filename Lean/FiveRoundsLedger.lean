import ParityGuard

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

/-!
The list contains current units, hidden descendants, and the old
reconstruction parents still to be processed. Revealing children
costs no credit because the children have always been in the list.
Completing a parent retires its own slot. A fresh unit has no unary
wrap and can be absorbed into a larger one.
-/
namespace FiveRoundsLedger
open ParityGuard

inductive Tag where
  | line (label : Role)
  | normal (sign : Role)
  | source
  | parent
  | sealed

abbrev Slot := Nat × Tag
abbrev Ledger := List Slot

def credit (s : Slot) : Nat :=
  match s.2 with
  | .line .idle | .normal .idle => 3
  | .line _ | .normal .minus | .source => 2
  | .normal .plus | .parent | .sealed => 1

def fuel (a : Ledger) := (a.map credit).sum

theorem limits (a : Ledger) : a.length ≤ fuel a ∧ fuel a ≤ 3*a.length := by
  induction a with
  | nil => simp [fuel]
  | cons s t ih =>
    have hv : 1 ≤ credit s ∧ credit s ≤ 3 := by
      unfold credit
      split <;> decide
    rw [show fuel (s::t) = credit s + fuel t by simp [fuel],List.length_cons]
    omega

structure Fork where
  root : Nat
  left : Nat
  right : Nat
  others : List Nat

def kids (b : Fork) := b.left::b.right::b.others

structure Family where
  singles : List Nat
  wraps : List (Nat × Nat)
  forks : List Fork

def nodes (f : Family) := f.singles ++ f.wraps.map Prod.fst ++ f.forks.map Fork.root
def below (f : Family) := f.wraps.map Prod.snd ++ f.forks.flatMap kids

def Start (n : Nat) (a : Ledger) : Prop :=
  ∃ f : Family,
    f.singles.length ≤ n ∧ (a.map Prod.fst).Nodup ∧ a.map Prod.fst ⊆ nodes f ∧
    (below f).Nodup ∧ below f ⊆ nodes f ∧ f.wraps.map Prod.snd ⊆ f.singles

theorem branches (bs : List Fork) : 2 * bs.length ≤ (bs.flatMap kids).length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [List.length_cons,List.flatMap_cons,List.length_append]
    have h : 2 ≤ (kids b).length := by simp [kids]
    omega

theorem initial {n : Nat} {a : Ledger} (h : Start n a) : fuel a ≤ 9*n := by
  obtain ⟨f,l,nd,sub,unique,exist,unary⟩ := h
  have used := ParityForecast.distinct_cost nd (fun _ hi => sub hi)
  have edges := ParityForecast.distinct_cost unique (fun _ hi => exist hi)
  have wrapped := ParityForecast.distinct_cost (List.nodup_append.mp unique).1
    (fun _ hi => unary hi)
  have arity := branches f.forks
  have := (limits a).2
  simp only [nodes,below,List.length_map,List.length_append] at used edges wrapped
  omega

inductive Action where
  | mark (key : Nat)
  | drop (key : Nat)
  | join (key arity : Nat)

def cost : Action → Nat
  | .join _ k => max 1 (k-1)
  | _ => 1

def joined : Action → Nat
  | .join _ _ => 1
  | _ => 0

def degree : Action → Nat
  | .join _ k => k
  | _ => 0

def debit (es : List Action) := (es.map cost).sum
def count (es : List Action) := (es.map joined).sum
def width (es : List Action) := (es.map degree).sum

theorem estimates (es : List Action) :
    count es ≤ es.length ∧ es.length ≤ debit es ∧ width es ≤ 2*debit es := by
  induction es with
  | nil => simp [debit,count,width]
  | cons e es ih =>
    cases e <;> simp only [count,width,debit,List.length_cons,List.map_cons,List.sum_cons,
      cost,joined,degree] at * <;> omega

theorem paid {es : List Action} (ne : es ≠ []) : 1 ≤ debit es :=
  Nat.le_trans (List.length_pos_iff.mpr ne) (estimates es).2.1

/-- For lines, the previously labelled endpoint remains labelled.
For a normal, a positive remains positive, and the previously labelled
bud of a negative persists unless the whole unit becomes positive. -/
inductive Moves : Ledger → Ledger → List Action → Prop where
  | reorder {a b : Ledger} (p : a.Perm b) : Moves a b []
  | line {a i r r'} (ne : r ≠ r')
      (left : r = Role.plus → r' = .plus)
      (right : r = Role.minus → r' = .minus) :
      Moves ((i,.line r)::a) ((i,.line r')::a) [.mark i]
  | normal {a i r r'} (ne : r ≠ r')
      (pos : r = Role.plus → r' = .plus)
      (neg : r = Role.minus → r' ≠ .plus → r' = .minus) :
      Moves ((i,.normal r)::a) ((i,.normal r')::a) [.mark i]
  | expose {a i t} (old : t ≠ Tag.sealed) : Moves ((i,t)::a) a [.drop i]
  | wrap {a i t} (j : Nat) (leaf : (∃ r, t = Tag.line r) ∨ t = .source) :
      Moves ((i,t)::a) ((j,.sealed)::a) [.join j 1]
  | merge {a} (j : Nat) {bs : Ledger} (many : 2 ≤ bs.length) :
      Moves (bs ++ a) ((j,.sealed)::a) [.join j bs.length]
  | trans {a b c es fs} (l : Moves a b es) (r : Moves b c fs) :
      Moves a c (es ++ fs)

theorem perm_cost {a b : List Nat} (p : a.Perm b) : a.sum = b.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ l r => exact l.trans r

theorem account {a b : Ledger} {es : List Action} (h : Moves a b es) :
    fuel b + debit es ≤ fuel a ∧ (es = [] → a.Perm b) := by
  induction h with
  | reorder p =>
    have eq := perm_cost (p.map credit)
    exact ⟨by simp [fuel,debit,eq],fun _ => p⟩
  | @line a i r r' ne left right =>
    cases r <;> cases r' <;> simp_all [fuel,debit,cost,credit] <;> omega
  | @normal a i r r' ne pos neg =>
    cases r <;> cases r' <;> simp_all [fuel,debit,cost,credit] <;> omega
  | @expose a i t old =>
    have h := (limits [(i,t)]).1
    simp [fuel,debit,cost] at *
    omega
  | @wrap a i t j leaf =>
    rcases leaf with ⟨r,rfl⟩|rfl
    · cases r <;> simp [fuel,debit,cost,credit] <;> omega
    simp [fuel,debit,cost,credit]; omega
  | @merge a j bs many =>
    have h := (limits bs).1
    simp [fuel,debit,cost,credit] at *
    omega
  | trans l r ih jh =>
    constructor
    · simp [debit] at *
      omega
    · intro p
      obtain ⟨u,v⟩ := List.append_eq_nil_iff.mp p
      exact (ih.2 u).trans (jh.2 v)

#print axioms limits
#print axioms branches
#print axioms initial
#print axioms estimates
#print axioms paid
#print axioms perm_cost
#print axioms account
end FiveRoundsLedger
