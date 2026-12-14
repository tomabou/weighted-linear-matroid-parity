import PortChartRackPoints

/-! The parent-first list chooses each maximal normal, including its opposite bud. Tails of nested sets cannot masquerade as distinct maximal blocks. -/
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

namespace Reopen
open ParityConnectGate (Below Laminar)
open ForestLine.Executable (Roster)
variable {g : ForestLine.Executable.Shelf F}

variable (v : Vault sc u g w)
include v

theorem inside (m : k∈w.cs) (n : l∈w.cs) (ne : k≠l)
    (sub : Below w.sets k l) (atK : cabin w k i=true) : w.sets l i=true := by
  rcases cabin_iff.mp atK with hit|rfl
  · exact sub _ hit
  exact (shared v m n ne).trans (sub _ (exclusive v m).2)

theorem comparable (m : k∈w.cs) (n : l∈w.cs)
    (atK : cabin w k i=true) (atL : cabin w l i=true) :
    Below w.sets k l ∨ Below w.sets l k := by
  rcases v.top.lam k m l n with a|a|apart
  · exact .inl a
  · exact .inr a
  by_cases eq : k=l
  · subst l; exact .inl fun _ x=>x
  have no (x : Nat) (a : w.sets k x=true) (b : w.sets l x=true) : False :=
    Bool.false_ne_true ((apart x a).symm.trans b)
  apply False.elim
  rcases cabin_iff.mp atK with a|a <;> rcases cabin_iff.mp atL with b|b
  · exact no i a b
  · exact no _ ((shared v n m (Ne.symm eq)).symm.trans (b ▸ a)) (exclusive v n).2
  · exact no _ (exclusive v m).2 ((shared v m n eq).symm.trans (a ▸ b))
  exact eq (budUnique v m n (a.symm.trans b))

theorem topAt (on : headKey w i=some k) : Top w k := by
  have m : k∈w.cs := List.mem_of_find?_eq_some on
  refine ⟨m,?_⟩
  intro l n sub
  apply Classical.byContradiction
  intro ne
  obtain ⟨atK,first,last,eq,away⟩ := List.find?_eq_some_iff_append.mp on
  have atL : cabin w l i=true :=
    cabin_iff.mpr (.inl (inside v m n (Ne.symm ne) sub atK))
  have ord := List.pairwise_reverse.mp v.top.order
  rw [eq] at n ord
  rcases List.mem_append.mp n with early|late
  · exact Bool.false_ne_true ((show cabin w l i=false from by simpa only [Bool.not_eq_true'] using away l early).symm.trans atL)
  have rel := (List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1).1
  exact rel l ((List.mem_cons.mp late).resolve_left ne) sub

theorem topUnique (m : Top w k) (n : Top w l)
    (atK : cabin w k i=true) (atL : cabin w l i=true) : k=l := by
  rcases comparable v m.1 n.1 atK atL with sub|sub
  · exact (m.2 _ n.1 sub).symm
  exact n.2 _ m.1 sub

theorem headKey_iff : headKey w i=some k ↔ Top w k ∧ cabin w k i=true := by
  refine ⟨fun on=>⟨topAt v on,List.find?_some (p:=fun z=>cabin w z i) on⟩,?_⟩
  rintro ⟨m,atK⟩
  cases eq : headKey w i with
  | none => exact False.elim (List.find?_eq_none.mp eq k m.1 atK)
  | some l => exact congrArg some (topUnique v (topAt v eq) m (List.find?_some (p:=fun z=>cabin w z i) eq) atK)

theorem ownerOf (m : k∈w.cs) (atK : cabin w k i=true) :
    ∃ l,headKey w i=some l ∧ Below w.sets k l := by
  cases eq : headKey w i with
  | none => exact False.elim (List.find?_eq_none.mp eq k m atK)
  | some l =>
    have top := topAt v eq
    refine ⟨l,rfl,?_⟩
    rcases comparable v m top.1 atK (List.find?_some (p:=fun z=>cabin w z i) eq) with sub|sub
    · exact sub
    rw [top.2 _ m sub]
    exact fun _ x=>x

theorem together (m : k∈w.cs) (atK : cabin w k i=true) (atJ : cabin w k j=true) :
    headKey w i=headKey w j := by
  obtain ⟨l,eq,sub⟩ := ownerOf v m atK
  rw [eq]
  apply Eq.symm
  have top := topAt v eq
  refine (headKey_iff v).mpr ⟨top,?_⟩
  by_cases e : k=l
  · exact e ▸ atJ
  exact cabin_iff.mpr (.inl (inside v m top.1 e sub atJ))

theorem outside (m : Top w k) (n : l∈w.cs) : w.sets l (bud w k)=false := by
  by_cases e : l=k
  · subst l;exact (exclusive v m.1).1
  apply Bool.eq_false_iff.mpr
  intro hit
  rcases comparable v m.1 n (cabin_iff.mpr (.inr rfl)) (cabin_iff.mpr (.inl hit)) with sub|sub
  · exact e (m.2 _ n sub)
  exact Bool.false_ne_true ((exclusive v m.1).1.symm.trans (sub _ hit))

#print axioms headKey_iff
#print axioms together
#print axioms outside
end Reopen
end Exit
end PortChart

