import RebuildBirth
/-! Exact decomposition of every old cross-boundary separation at
the two fresh slots. It works also for unrepresented zero-price cuts. -/
namespace RebuildSegment
open Lean.Grind ParityBud ParityConnectGate RebuildGeometry RebuildMove
  RebuildPrices RebuildLive RebuildGraft RebuildGraftDual RebuildBorderShape RebuildBorder
  RebuildDropDual RebuildChildren RebuildBirth

variable {F P : Type} {s : State F P} {k t x y r g : Nat} (h : Seed s k)
include h

theorem equalSide (m : t ∈ s.cs) : s.w.S t (tip s.w k) = s.w.S t (bud s.w k) := by
  have q := h.others _ m
  unfold R C at q
  unfold tip bud
  split
  · exact q
  exact q.symm

theorem project (m : t ∈ s.cs) (out : s.w.S k x = false) (inside : s.w.S k y = true) :
    s.w.S t x = s.w.S t (tip s.w k) ∨ s.w.S t (tip s.w k) = s.w.S t y := by
  obtain ⟨a,b,_⟩ := tips h
  rcases h.lam _ m with low|high|off
  · exact .inr ((low _ a).trans (low _ inside).symm)
  · have p : s.w.S t x ≠ true := fun e => Bool.false_ne_true (out.symm.trans (high _ e))
    have q : s.w.S t (bud s.w k) ≠ true := fun e =>
      Bool.false_ne_true (b.symm.trans (high _ e))
    rw [equalSide h m]
    exact .inl (by grind)
  exact .inr ((off _ a).trans (off _ inside).symm)

variable [IntModule P]
theorem segment (out : s.w.S k x = false) (inside : s.w.S k y = true) :
    sep s.w.S s.p.q s.cs x y =
      sep s.w.S s.p.q s.cs x (tip s.w k) + sep s.w.S s.p.q s.cs (bud s.w k) y := by
  have aux : ∀ cs : List Nat, cs ⊆ s.cs →
      sep s.w.S s.p.q cs x y =
        sep s.w.S s.p.q cs x (tip s.w k) + sep s.w.S s.p.q cs (bud s.w k) y := by
    intro cs sub
    induction cs with
    | nil => simp [sep]; grind
    | cons t ts ih =>
      have m := sub (List.mem_cons_self (a:=t))
      rw [sep,sep,sep,ih (fun _ m => sub (List.mem_cons_of_mem _ m)),←equalSide h m]
      rcases project h m out inside with a|a
      · rw [a]; grind
      rw [a]; grind
  exact aux s.cs (fun _ m => m)

theorem pairZero : sep s.w.S s.p.q s.cs (tip s.w k) (bud s.w k) = 0 := by
  have aux : ∀ cs : List Nat, cs ⊆ s.cs →
      sep s.w.S s.p.q cs (tip s.w k) (bud s.w k) = 0 := by
    intro cs sub
    induction cs with
    | nil => rfl
    | cons t ts ih =>
      rw [sep,ite_eq_left (equalSide h (sub List.mem_cons_self)),
        ih (fun _ m => sub (List.mem_cons_of_mem _ m))]
      grind
  exact aux s.cs (fun _ m => m)

variable [LE P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

theorem rightFee (out : s.w.S k r = false) (inside : s.w.S k y = true)
    (edge : sep s.w.S s.p.q s.cs r y ≤ s.p.a r + s.p.a y) :
    sep s.w.S s.p.q s.cs (tip s.w k) y ≤ fee s k r + s.p.a y := by
  rw [segment h out inside] at edge
  have z : sep s.w.S s.p.q s.cs (tip s.w k) y = sep s.w.S s.p.q s.cs (bud s.w k) y := by
    have aux : ∀ cs : List Nat, cs ⊆ s.cs →
        sep s.w.S s.p.q cs (tip s.w k) y = sep s.w.S s.p.q cs (bud s.w k) y := by
      intro cs sub
      induction cs with
      | nil => rfl
      | cons t ts ih =>
        rw [sep,sep,equalSide h (sub List.mem_cons_self),
          ih (fun _ m => sub (List.mem_cons_of_mem _ m))]
    exact aux s.cs (fun _ m => m)
  unfold RebuildBirth.fee
  grind

theorem leftFee (out : s.w.S k r = false) (ing : s.w.S k g = true) (exo : s.w.S k x = false)
    (tie : sep s.w.S s.p.q s.cs r g = s.p.a r + s.p.a g)
    (edge : sep s.w.S s.p.q s.cs x g ≤ s.p.a x + s.p.a g) :
    sep s.w.S s.p.q s.cs x (bud s.w k) ≤ s.p.a x + -fee s k r := by
  rw [segment h out ing] at tie
  rw [segment h exo ing] at edge
  have z : sep s.w.S s.p.q s.cs x (tip s.w k) = sep s.w.S s.p.q s.cs x (bud s.w k) := by
    have aux : ∀ cs : List Nat, cs ⊆ s.cs →
        sep s.w.S s.p.q cs x (tip s.w k) = sep s.w.S s.p.q cs x (bud s.w k) := by
      intro cs sub
      induction cs with
      | nil => rfl
      | cons t ts ih =>
        rw [sep,sep,equalSide h (sub List.mem_cons_self),
          ih (fun _ m => sub (List.mem_cons_of_mem _ m))]
    exact aux s.cs (fun _ m => m)
  unfold RebuildBirth.fee
  grind

theorem mixed (out : s.w.S k r = false) (ing : s.w.S k g = true)
    (exo : s.w.S k x = false) (inside : s.w.S k y = true)
    (tie : sep s.w.S s.p.q s.cs r g = s.p.a r + s.p.a g)
    (left : sep s.w.S s.p.q s.cs x g ≤ s.p.a x + s.p.a g)
    (right : sep s.w.S s.p.q s.cs r y ≤ s.p.a r + s.p.a y) :
    sep s.w.S s.p.q s.cs x y ≤ s.p.a x + s.p.a y := by
  rw [segment h out ing] at tie
  rw [segment h exo ing] at left
  rw [segment h out inside] at right
  rw [segment h exo inside]
  grind

#print axioms equalSide
#print axioms project
#print axioms segment
#print axioms pairZero
#print axioms rightFee
#print axioms leftFee
#print axioms mixed

end RebuildSegment
