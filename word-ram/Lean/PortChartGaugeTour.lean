import PortChartGaugeVisit

/-! All repeated controller-side gauge choices are bounded and preserve the mathematical vault, even if the local selector misses. At most one rank-one update is emitted per key, and currently inspected target slots total at most width times the number of keys. This does not bill the selector itself. -/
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

variable [DecidableEq P]
variable {ks : List Nat} {a₁ a₂ : Tray F}

def packet (w : Books P) (pick : Pick F) (g : Tray F) (k : Nat) : Update F :=
  let zero : Update F := ⟨fun _=>0,fun _=>0⟩
  match pick g k with
  | none => zero
  | some r => if accepts g w k r then ⟨left g w k r,right g w k r⟩ else zero

def stream (w : Books P) (pick : Pick F) : Tray F → List Nat → List (Update F)
  | _, [] => []
  | g, k::ks => packet w pick g k :: stream w pick (visit w pick g k) ks

def work (w : Books P) (pick : Pick F) : Tray F → List Nat → Nat
  | _, [] => 0
  | g, k::ks => (support w k g.axes).length + work w pick (visit w pick g k) ks

def amount (xs : List (Update F)) (i j : Nat) :=
  (xs.map (fun e=>e.1 i * e.2 j)).sum

structure Tour (sc : Scalars P) (u : Input F P) (w : Books P) (pick : Pick F)
    (g a : Tray F) (ks : List Nat) : Prop extends Layout g a where
  vault : Vault sc u a w
  seed : ∀ z,Residual sc u g w z → Residual sc u a w z
  count : (stream w pick g ks).length=ks.length
  effect : ∀ i j,a.M i j=g.M i j+amount (stream w pick g ks) i j
  debit : work w pick g ks ≤ ks.length*g.axes.length
  kept : ∀ l∈w.cs, (∀k∈ks,¬Below w.sets k l) → Kept g a w l

variable (v : Vault sc u g w)
include v

theorem impact (pick : Pick F) (k i j : Nat) :
    let d := packet w pick g k
    (visit w pick g k).M i j=g.M i j+d.1 i*d.2 j := by
  simp only [packet,visit]
  cases pick g k with
  | none => simp only;grind
  | some r =>
    by_cases e : accepts g w k r=true
    · simp only [ite_eq_left e]
      exact rankOne v (test.mp e).key r i j
    simp only [ite_eq_right e]
    grind

variable [Std.IsLinearOrder P] [OrderedAdd P]

theorem tour (pick : Pick F) (ks : List Nat) :
    Tour sc u w pick g (traverse w pick g ks) ks := by
  induction ks generalizing g with
  | nil =>
    refine ⟨⟨rfl,rfl,rfl,rfl⟩,v,fun _ h=>h,rfl,?_,?_,fun _ _ _=>Kept.refl _ _ _⟩
    · intro i j
      simp only [traverse,List.foldl_nil,amount,stream,List.map_nil,List.sum_nil]
      grind
    simp only [work,List.length_nil,Nat.zero_mul,Nat.le_refl]
  | cons k xs ih =>
    have mv := advance v pick k
    have rest := ih mv.vault
    refine ⟨mv.toLayout.trans rest.toLayout,rest.vault,fun _ h=>rest.seed _ (mv.seed _ h),
      ?_,?_,?_,?_⟩
    · rw [stream,List.length_cons,rest.count,List.length_cons]
    · intro i j
      change (traverse w pick (visit w pick g k) xs).M i j=_
      rw [rest.effect,impact v pick k i j]
      simp only [stream,amount,List.map_cons,List.sum_cons]
      grind
    · rw [work,List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*_)]
      have cap := rest.debit
      rw [mv.toLayout.axes] at cap
      exact Nat.add_le_add mv.cost cap
    intro l m no
    exact (mv.kept _ m (no _ List.mem_cons_self)).trans
      (rest.kept _ m (fun x mx=>no _ (List.mem_cons_of_mem _ mx)))

theorem bounded (pick : Pick F) :
    Tour sc u w pick g (sweep w pick g) w.cs.reverse ∧
    (stream w pick g w.cs.reverse).length=w.cs.length ∧
    work w pick g w.cs.reverse≤w.cs.length*g.axes.length := by
  have b := tour v pick w.cs.reverse
  exact ⟨b,b.count.trans List.length_reverse,by simpa only [List.length_reverse] using b.debit⟩

#print axioms tour
#print axioms bounded
end Gauge
end Reopen
end Exit
end PortChart

