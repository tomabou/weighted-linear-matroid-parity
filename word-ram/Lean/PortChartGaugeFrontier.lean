import PortChartGaugeAtlas

/-! A frontier bit refers to the largest previously visited cut containing its axis, or is true when no prior cut contains that axis. Laminarity replaces descendant-set scans by this one bit. -/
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

namespace Heritage
open ForestLine.Executable (Proposal)
open ParityPeelPass (Gate hull Secure Before fix legal same local_change)
open ParityPeelMixed (Away current)
open ParityBR (Graph)
variable {Q : Type} [IntModule Q] [LE Q] [LT Q] {d : Proposal F Q}
  {G : Graph Nat} {A M N : Nat→Nat→F} {rs X Y R C : List Nat}
  {p q : Gate Nat} {ps qs : List (Gate Nat)}
variable {a₀ : Log F} {f : Pick F} {xs ys ks : List Nat}

def Order (w : Books P) (xs : List Nat) := xs.Pairwise (fun i j=>¬Below w.sets j i)

structure Maximal (w : Books P) (xs : List Nat) (i j : Nat) : Prop where
  seen : j∈xs
  active : w.sets j i=true
  max : ∀l∈xs,w.sets l i=true→Below w.sets l j

def Current (w : Books P) (xs : List Nat) (a : Log F) :=
  ∀i,(a.visible i=true ∧ ∀j∈xs,w.sets j i=false) ∨
    ∃j,Maximal w xs i j ∧ (a.visible i=true ↔ i∈a.table j)

omit [IntModule P] [LE P] [DecidableLE P] in
theorem prior (lam : Laminar w.sets w.cs) (m : k∈w.cs) (n : j∈w.cs)
    (e : ¬Below w.sets k j) (active : w.sets k i=true) (old : w.sets j i=true) :
    Below w.sets j k := by
  rcases lam _ n _ m with sub|sub|apart
  · exact sub
  · exact False.elim (e sub)
  exact False.elim (Bool.false_ne_true ((apart _ old).symm.trans active))

variable [DecidableEq P]

omit [LE P] [DecidableLE P] in
theorem Current.advance (now : Current w xs a₀) (lam : Laminar w.sets w.cs)
    (m : k∈w.cs) (sub : xs⊆w.cs) (e : ∀j∈xs,¬Below w.sets k j) (f : Pick F) :
    Current w (xs++[k]) (record w f a₀ k) := by
  intro i
  by_cases inK : w.sets k i=true
  · right
    refine ⟨k,⟨List.mem_append_right _ List.mem_cons_self,inK,?_⟩,?_⟩
    · intro l ml active
      rcases List.mem_append.mp ml with e₁|e₁
      · exact prior lam m (sub e₁) (e _ e₁) inK active
      have hl : l=k := List.mem_singleton.mp e₁
      rw [hl]
      exact fun _ h=>h
    simp only [record,ite_eq_left inK,ite_true,marked]
  have bit : (record w f a₀ k).visible i=a₀.visible i := ite_eq_right inK
  rcases now i with ⟨h,absent⟩|⟨j,high,t⟩
  · left
    refine ⟨bit.trans h,?_⟩
    intro l ml
    rcases List.mem_append.mp ml with e₁|e₁
    · exact absent _ e₁
    rw [List.mem_singleton.mp e₁]
    exact Bool.eq_false_iff.mpr inK
  right
  have ne : j≠k := fun eq=>inK (eq ▸ high.active)
  refine ⟨j,⟨List.mem_append_left _ high.seen,high.active,?_⟩,?_⟩
  · intro l ml active
    rcases List.mem_append.mp ml with e₁|e₁
    · exact high.max l e₁ active
    exact False.elim (inK ((List.mem_singleton.mp e₁) ▸ active))
  rw [bit,show (record w f a₀ k).table j=a₀.table j from ite_eq_right ne]
  exact t

omit [LE P] [DecidableLE P] in
theorem Current.continue (now : Current w xs a₀) (lam : Laminar w.sets w.cs)
    (sub : xs++ys⊆w.cs) (ord : Order w (xs++ys)) (f : Pick F) :
    Current w (xs++ys) (write w f a₀ ys) := by
  induction ys generalizing xs a₀ with
  | nil => rw [List.append_nil];exact now
  | cons k ys ih =>
    have m := sub (List.mem_append_right _ List.mem_cons_self)
    have e := (List.pairwise_append.mp ord).2.2
    have b := now.advance lam m (fun _ n=>sub (List.mem_append_left _ n))
      (fun _ n=>e _ n _ List.mem_cons_self) f
    have eq : (xs++[k])++ys=xs++k::ys := by rw [List.append_assoc,List.singleton_append]
    have step := ih b (eq.symm ▸ sub) (eq.symm ▸ ord)
    rw [eq] at step
    exact step

omit [LE P] [DecidableLE P] in
theorem current (lam : Laminar w.sets w.cs) (sub : xs⊆w.cs) (ord : Order w xs)
    (f : Pick F) (g : Tray F) (routes : MapBook) :
    Current w xs (write w f (initialLog g routes) xs) :=
  Current.continue (xs:=[]) (fun _=>.inl ⟨rfl,fun _ m=>nomatch m⟩) lam sub ord f

#print axioms Current.advance
#print axioms current
end Heritage
end Gauge
end Reopen
end Exit
end PortChart

