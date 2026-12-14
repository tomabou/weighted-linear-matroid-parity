import PortChartGaugeSpineTight

/-! Localize prices to an arbitrary key by masking endpoint prices and charging each cut the resulting value of its own dummy pair. A laminarity identity gives this local charge on every edge not crossing the key. -/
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

namespace Gauge
open ForestLine.Executable (Shelf)
open ForestLine.CutShear (triangle shifted)
open ParityProjection (perform turn clears)
open ParityTight (sep_symm)
variable {routes : Nat→List Nat} {origin : Lex P} {x y : Nat}

namespace Spine
open ForestLine.Executable (Proposal)
open ParityPeelPass (Gate)
open ParityShieldTerm (floorCost)
open ParityShieldDet (Uses)
open ParityBR (Graph)
variable {Q : Type} [IntModule Q] [LE Q] [LT Q] {d : Proposal F Q}
  {G : Graph Nat} {A M : Nat→Nat→F} {rs X Y R : List Nat} {es : List (Nat×Nat)}

def localPay (w : Books P) (k i : Nat) := if w.sets k i then w.p i else 0
def tariff (w : Books P) (k l : Nat) :=
  localPay w k (w.link l).1 + localPay w k (w.link l).2

omit [LE P] [DecidableLE P] in
theorem masked (w : Books P) (k : Nat) (R : List Nat) :
    price (localPay w k) R = price w.p (R.filter (w.sets k)) := by
  induction R with
  | nil => rfl
  | cons i R ih =>
    unfold price at *
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons]
    cases e : w.sets k i <;>
      simp only [localPay,e,Bool.false_eq_true,↓reduceIte,List.map_cons,List.sum_cons] <;> grind

variable (v : Vault sc u g w) (m : k∈w.cs)
include v m

theorem side (n : l∈w.cs) (same : w.sets k i=w.sets k j)
    (cross : w.sets l i≠w.sets l j) :
    w.sets k (w.link l).1=w.sets k i ∧ w.sets k (w.link l).2=w.sets k i := by
  have a := (v.own _ n _ n).mpr rfl
  have e : k≠l := fun e=>cross (e ▸ same)
  have b : w.sets k (w.link l).1=w.sets k (w.link l).2 :=
    Classical.byContradiction (fun ne=>e ((v.own _ m _ n).mp ne))
  rcases v.top.lam _ m _ n with sub|sub|apart
  · unfold Below at sub
    cases f : w.sets k (w.link l).1 <;> cases t : w.sets k i <;> grind only
  · unfold Below at sub
    cases f : w.sets l (w.link l).1 <;> cases t : w.sets l i <;>
      cases z : w.sets l (w.link l).2 <;> cases q : w.sets l j <;> grind only
  cases f : w.sets k (w.link l).1 <;> cases t : w.sets k i <;> grind only

theorem localEq (same : w.sets k i=w.sets k j) :
    sep w.sets (tariff w k) w.cs i j =
      if w.sets k i then sep w.sets w.q w.cs i j else 0 := by
  suffices ∀xs,xs⊆w.cs→sep w.sets (tariff w k) xs i j=
      if w.sets k i then sep w.sets w.q xs i j else 0 from this _ (fun _ a=>a)
  intro xs
  induction xs with
  | nil => intro;simp only [sep,ite_self]
  | cons l ls ih =>
    intro sub
    have n := sub List.mem_cons_self
    rw [sep,sep,ih (fun _ e=>sub (List.mem_cons_of_mem _ e))]
    by_cases q : w.sets l i=w.sets l j
    · simp only [ite_eq_left q];grind
    obtain ⟨left,right⟩ := side v m n same q
    simp only [ite_eq_right q,tariff,localPay,left,right]
    have z := v.due _ n
    split <;> grind only

theorem linkEq :
    sep w.sets (tariff w k) w.cs (w.link k).1 (w.link k).2=tariff w k k := by
  suffices ∀ xs : List Nat,xs⊆w.cs→xs.Nodup→
      sep w.sets (tariff w k) xs (w.link k).1 (w.link k).2 =
      if k∈xs then tariff w k k else 0 by
    rw [this _ (fun _ a=>a) v.unique,ite_eq_left m]
  intro xs
  induction xs with
  | nil => intro;intro;simp [sep]
  | cons l ls ih =>
    intro sub nd
    obtain ⟨off,tail⟩ := List.nodup_cons.mp nd
    have eq := v.own _ (sub List.mem_cons_self) _ m
    rw [sep,ih (fun _ e=>sub (List.mem_cons_of_mem _ e)) tail]
    simp only [List.mem_cons]
    grind only

#print axioms side
#print axioms localEq
#print axioms linkEq
end Spine
end Gauge
end Reopen
end Exit
end PortChart

