import PortChartGaugeTour

/-! A child-first induction for arbitrary local certifications. A key already processed cannot be invalidated by its future ancestors or unrelated siblings. Completion requires a genuine local construction on the reachable current frame, never a global finish oracle. -/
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

variable [DecidableEq P] {a₁ a₂ : Tray F} {ks : List Nat}
    {pick : Pick F} {R : Tray F→Nat→Prop}

def Reached (w : Books P) (pick : Pick F) (base g : Tray F) (suffix : List Nat) :=
  ∃ before,w.cs.reverse=before++suffix ∧ g=traverse w pick base before

def Stable (w : Books P) (R : Tray F→Nat→Prop) :=
  ∀ {a₁ a₂ k},Kept a₁ a₂ w k → R a₁ k → R a₂ k

def Rule (sc : Scalars P) (u : Input F P) (w : Books P) (pick : Pick F)
    (base : Tray F) (R : Tray F→Nat→Prop) : Prop :=
  ∀ a k ks, Reached w pick base a (k::ks) → Vault sc u a w → k∈w.cs →
    (∀ l∈w.cs,l≠k→Below w.sets l k→R a l) → R (visit w pick a k) k

omit [LE P] [DecidableLE P] in
theorem Reached.next (h : Reached w pick a₁ g (k::ks)) :
    Reached w pick a₁ (visit w pick g k) ks := by
  obtain ⟨xs,e,rfl⟩ := h
  refine ⟨xs++[k],?_,?_⟩
  · rw [e,List.append_assoc,List.singleton_append]
  unfold traverse
  rw [List.foldl_append]
  rfl

variable [Std.IsLinearOrder P] [OrderedAdd P]

theorem backward (reg : Stable w R) (fix : Rule sc u w pick a₁ R) (v : Vault sc u g w)
    (state : Reached w pick a₁ g ks) (sub : ks⊆w.cs)
    (ord : ks.Pairwise (fun i j=>¬Below w.sets j i))
    (history : ∀ l∈w.cs,l∉ks→R g l ∧ ∀ i∈ks,¬Below w.sets i l) :
    ∀ l∈w.cs,R (traverse w pick g ks) l := by
  induction ks generalizing g with
  | nil => exact fun l m=>(history l m (by simp)).1
  | cons k xs ih =>
    have m := sub List.mem_cons_self
    obtain ⟨later,ordered⟩ := List.pairwise_cons.mp ord
    have now := advance v pick k
    have ok : R (visit w pick g k) k := by
      refine fix g k xs state v m ?_
      intro l ml ne below
      refine (history l ml ?_).1
      intro mem
      exact later l ((List.mem_cons.mp mem).resolve_left ne) below
    refine ih now.vault state.next (fun _ e=>sub (List.mem_cons_of_mem _ e)) ordered ?_
    intro l ml absent
    by_cases eq : l=k
    · subst l; exact ⟨ok,later⟩
    have old := history l ml (fun y=>absent ((List.mem_cons.mp y).resolve_left eq))
    exact ⟨reg (now.kept _ ml (old.2 _ List.mem_cons_self)) old.1,
      fun i mi=>old.2 _ (List.mem_cons_of_mem _ mi)⟩

theorem certify (v : Vault sc u g w) (reg : Stable w R) (fix : Rule sc u w pick g R) :
    ∀ k∈w.cs,R (sweep w pick g) k :=
  backward reg fix v ⟨[],rfl,rfl⟩ (fun _ e=>List.mem_reverse.mp e)
    v.top.order (fun _ m no=>False.elim (no (List.mem_reverse.mpr m)))

def Fitted (sc : Scalars P) (u : Input F P) (w : Books P) (routes : Nat→List Nat)
    (a : Tray F) (k : Nat) := Settled sc u a w routes k

omit [Std.IsLinearOrder P] [OrderedAdd P] [DecidableEq P] [DecidableLE P] [DecidableEq F] in
theorem durable : Stable w (Fitted sc u w routes) := fun kept fit=>kept.settled fit

theorem prepared (v : Vault sc u g w)
    (fix : Rule sc u w pick g (Fitted sc u w routes)) :
    Dormant sc u (sweep w pick g) w routes :=
  dormant (tour v pick w.cs.reverse).vault (certify v durable fix)

theorem reset (v : Vault sc u g w) (even : u.m%2=0) (seed : Residual sc u g w origin)
    (fix : Rule sc u w pick g (Fitted sc u w routes)) :
    let a := sweep w pick g
    let f := stage u a w origin routes
    Station sc u f w ∧ Free u f.desk f.mark ∧ Roots sc u f ∧ a.B=g.B ∧
      Tour sc u w pick g a w.cs.reverse := by
  have trace := tour v pick w.cs.reverse
  have ready := restart trace.vault even (trace.seed _ seed) (prepared v fix)
  exact ⟨ready.1,ready.2.1,ready.2.2.1,trace.realB,trace⟩

#print axioms certify
#print axioms prepared
#print axioms reset
end Gauge
end Reopen
end Exit
end PortChart

