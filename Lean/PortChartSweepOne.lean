import PortChartFlush
import PortChartOwners

/-! One deterministic sweep instruction. A previous zero at depth no larger than the current target depth cannot be recreated, even when that previous sender is a parent of several other units. -/
namespace PortChart
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortController SinglePortStart ParityPad ParityBridge ParityLayout ParityBud
open PortPivot PortEvent
open ParityPrice (Lex)
open ParityPriceDigits (count)

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
variable {sc : Scalars P} {u : Input F P} {i j k l r t b d : Nat}


namespace Exit
open ForestLine.Executable (Book Desk Fork Cutout Clip)
open ParityProgressWitness (height)
open ParityPivotDual (col)
open ParityOptimal (pop_append dummy_price)
variable {a : Desk F P} {mark : Nat → Option Nat} {c : Cutout}

open ParityGuard (Role move)
open ParityShieldPort (depth)
open ForestLine (Touch)
open ForestLine.Executable (Frontline)
variable {w : Books P} {δ : Lex P}

open ForestLine.Executable.Desk (Response)
open ParityGuard (Closed)
open ParityDefect (single defect)
variable {s z y : Frontline F P} {u₁ u₂ : Books P} {response : Response}

namespace Sweeper
open Potential (rank)
variable [Std.IsLinearOrder P] [OrderedAdd P]
variable {xs : List Nat}

def lane (s : Frontline F P) (i : Nat) := s.desk.s.depth (s.desk.s.g.block i)

def Eligible (s : Frontline F P) (i r : Nat) : Prop :=
  s.desk.s.g.role i=.plus ∧ s.desk.s.prev (s.desk.s.g.block i)=some r ∧
    s.mark (s.desk.s.g.block i)=some (s.desk.s.entry i)

def Clean (s : Frontline F P) (i : Nat) : Prop :=
  ∀ r, Eligible s i r → ¬ Touch s.desk.shelf.M r i

def Clear (s : Frontline F P) : Prop := ∀ i,Clean s i

def choose (s : Frontline F P) (i : Nat) : Option Nat :=
  match s.desk.s.prev (s.desk.s.g.block i) with
  | none => none
  | some r =>
    if s.desk.s.g.role i=.plus ∧ s.mark (s.desk.s.g.block i)=some (s.desk.s.entry i) ∧
        (s.desk.shelf.M r i ≠ 0 ∨ s.desk.shelf.M i r ≠ 0)
    then some r else none

def probe (s : Frontline F P) (i : Nat) :=
  match choose s i with
  | none => s
  | some r => erase s i r

inductive Visit (sc : Scalars P) (u : Input F P) (w : Books P) :
    Frontline F P → Nat → Frontline F P → Prop
  | skip {s : Frontline F P} {i : Nat} (h : Station sc u s w) (q : s.desk.s.Calm s.desk.shelf.M) (clear : Clean s i) :
      Visit sc u w s i s
  | edit {s : Frontline F P} {i r : Nat} (h : Station sc u s w) (p : s.desk.Eager i r)
      (key : s.mark (s.desk.s.g.block i)=some (s.desk.s.entry i)) :
      Visit sc u w s i (erase s i r)

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem visit (h : Station sc u s w) (q : s.desk.s.Calm s.desk.shelf.M) (i : Nat) :
    Visit sc u w s i (probe s i) := by
  unfold probe choose
  cases e : s.desk.s.prev (s.desk.s.g.block i) with
  | none =>
    refine .skip h q ?_
    intro r ok
    have eq := ok.2.1
    rw [e] at eq
    contradiction
  | some r =>
    dsimp only
    by_cases yes : s.desk.s.g.role i=.plus ∧ s.mark (s.desk.s.g.block i)=some (s.desk.s.entry i) ∧
        (s.desk.shelf.M r i ≠ 0 ∨ s.desk.shelf.M i r ≠ 0)
    · rw [ite_eq_left yes]
      exact .edit h ⟨yes.1,e,yes.2.2,q⟩ yes.2.1
    rw [ite_eq_right yes]
    refine .skip h q ?_
    intro j ok hit
    have eq := Option.some.inj (e.symm.trans ok.2.1)
    exact yes ⟨ok.1,ok.2.2,eq.symm ▸ hit⟩

namespace Visit
variable (v : Visit sc u w s i z)
include v

theorem after : Station sc u z w ∧ z.desk.s.Calm z.desk.shelf.M := by
  cases v with
  | skip h q _ => exact ⟨h,q⟩
  | edit h p key => exact ⟨remain h p key,p.quiet h.armed.ready.live⟩

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem lanes : lane z=lane s := by cases v <;> rfl

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem clear : Clean z i := by
  cases v with
  | skip _ _ c => exact c
  | @edit r h p key =>
    intro j ok
    have eq := Option.some.inj (p.parent.symm.trans ok.2.1)
    subst j
    exact p.scrubCleared h.armed.ready.live h.armed.ready.side

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem keep (old : Clean s j) (early : lane s j ≤ lane s i) : Clean z j := by
  by_cases e : j=i
  · subst j;exact v.clear
  cases v with
  | skip => exact old
  | @edit r h p key =>
    intro k ok hit
    have stem : lane s k < lane s j := (h.armed.ready.live.book.parent _ _ ok.1 ok.2.1).2.1
    have ne : k≠i := fun eq=>Nat.not_lt_of_le early (eq ▸ stem)
    have still (x y : Nat) (a : x≠i) (b : y≠i) :
        (erase s i r).desk.shelf.M x y=s.desk.shelf.M x y := by
      apply Classical.byContradiction
      intro n
      rcases Desk.scrubDiff (a:=s.desk) (y:=i) (r:=r) n with l|l
      · exact b l.1
      exact a l.1
    exact old _ ok (by unfold Touch at hit ⊢; rw [still _ _ ne e,still _ _ e ne] at hit;exact hit)

theorem phase (h : OpenPhase sc u s w) : OpenPhase sc u z w := by
  have after := v.after.1
  cases v with
  | skip => exact h
  | edit => exact ⟨after,h.free,h.forward,h.even,h.positive⟩

omit [Std.IsLinearOrder P] [OrderedAdd P] in
theorem structural : z.desk.s=s.desk.s ∧ z.mark=s.mark ∧ z.pool=s.pool ∧
    z.desk.shelf.axes=s.desk.shelf.axes ∧ z.desk.shelf.B=s.desk.shelf.B ∧
    rank z.desk z.mark=rank s.desk s.mark := by
  cases v <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem tight (eq : sep w.sets w.q w.cs j k=w.p j+w.p k) :
    z.desk.shelf.M j k=s.desk.shelf.M j k := by
  cases v with
  | skip => rfl
  | edit h p key => exact allTight h p key eq

#print axioms clear
#print axioms keep
#print axioms phase
end Visit
end Sweeper
end Exit
end PortChart
