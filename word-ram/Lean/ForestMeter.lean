import ForestQuietAgain

/-!
Frontier fuel evaluated directly on arrays. A contraction coarsens
the partition and never loses an old sender. An explicit post-pivot
scan supplies a strict one-bit drop even for a singleton enclosure.
No budget is passed into this calculation by a caller.
-/
namespace ForestLine.Executable
open Lean.Grind ParityGuard ParityBud ParityExplore ParityFrontier ParityFrontierRound
  ParityCode ParityPrice ParityCollision

variable {F P : Type} {A R R' : List Nat} {f g : Nat → Nat} {i j : Nat}

def primary (A : List Nat) (f : Nat → Nat) :=
  A.filter fun i => A.all (fun z => decide (f z = f i → i ≤ z))

def unreached (A : List Nat) (f : Nat → Nat) (R : List Nat) :=
  A.filter fun i => !(R.any (fun z => decide (f z = f i)))

def fuel (A : List Nat) (f : Nat → Nat) (R : List Nat) (hit : Bool) :=
  2 * ((primary A f).length + (unreached A f R).length) + if hit then 1 else 0

theorem primaryLe (group : ∀ i j, f i = f j → g i = g j) :
    primary A g ⊆ primary A f := by
  intro i h
  simp only [primary,List.mem_filter,List.all_eq_true,decide_eq_true_eq] at h ⊢
  exact ⟨h.1,fun j mj e => h.2 _ mj (group _ _ e)⟩

theorem unreachedLe (group : ∀ i j, f i = f j → g i = g j)
    (keep : R ⊆ R') : unreached A g R' ⊆ unreached A f R := by
  intro i h
  simp only [unreached,List.mem_filter,Bool.not_eq_true',List.any_eq_false,
    decide_eq_true_eq] at h ⊢
  exact ⟨h.1,fun j mj e => h.2 _ (keep mj) (group _ _ e)⟩

theorem fuelDrop (nd : A.Nodup) (group : ∀ i j, f i = f j → g i = g j)
    (keep : R ⊆ R') : fuel A g R' false < fuel A f R true := by
  have a := ParityForecast.distinct_cost
    (show (primary A g).Nodup from nd.filter _) (fun _ m => primaryLe (A:=A) group m)
  have b := ParityForecast.distinct_cost
    (show (unreached A g R').Nodup from nd.filter _)
    (fun _ m => unreachedLe (A:=A) group keep m)
  simp only [fuel,Bool.false_eq_true,↓reduceIte]
  omega

theorem fuelBound (A R : List Nat) (f : Nat → Nat) (hit : Bool) :
    fuel A f R hit < 4 * A.length + 2 := by
  have a : (primary A f).length ≤ A.length := List.length_filter_le _ _
  have b : (unreached A f R).length ≤ A.length := List.length_filter_le _ _
  unfold fuel
  split <;> omega

#print axioms primaryLe
#print axioms unreachedLe
#print axioms fuelDrop
#print axioms fuelBound

namespace Ticket
variable [IntModule P] [DecidableEq P] [Field F] [DecidableEq F]
  (e : Ticket F P) (u : Input F P)

def strongAt (p : Nat × Nat) :=
  decide (e.regroup u p.1 ≠ e.regroup u p.2 ∧
    e.b.state.h p.1 + e.b.state.h p.2 = 0 ∧
    ((e.again u).M p.1 p.2 ≠ 0 ∨ (e.again u).M p.2 p.1 ≠ 0))

def rescan := (Clock.panel (e.extended u) (e.extended u)).find? (e.strongAt u)

def before := fuel (ends (lines u)) ((select u e.z).blockAt u) e.b.state.R true
def after := fuel (ends (lines u)) (e.regroup u) (e.extended u) (e.rescan u).isSome

end Ticket
end ForestLine.Executable
