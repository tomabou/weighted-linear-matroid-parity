import PortChartRackFrame

/-! Reinstall signed prices as root-frame escrow and derive feasible exterior heights. No externally supplied phase feasibility, marked ownership or dual packet is used. -/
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

variable {routes : Nat→List Nat} {origin : Lex P}
variable (v : Vault sc u g w) (even : u.m%2=0)
include v

theorem topBud (top : Top w k) : headKey w (bud w k)=some k :=
  (headKey_iff v).mpr ⟨top,cabin_iff.mpr (.inr rfl)⟩

theorem topBlock (top : Top w k) : block u w (bud w k)=grand u+k := by
  rw [block,topBud v top]

theorem topIdle (top : Top w k) : role u g w routes (bud w k)=.idle :=
  (normalIdle (topBud v top)).mpr (.inl rfl)

theorem cross (i j : Nat) (out : block u w i≠block u w j) (nz : g.M i j≠0) :
    sep w.sets w.q w.cs i j≤w.p i+w.p j ∧
    sep w.sets w.q w.cs i j=depth w.sets w.q w.cs i+depth w.sets w.q w.cs j :=
  ⟨v.dual i j nz, Border.disjoint (fun _ m x y=>False.elim
    (out (sameBlock v m (cabin_iff.mpr (.inl x)) (cabin_iff.mpr (.inl y)))))⟩

theorem oriented : (desk u g w origin routes).Oriented := by
  refine ⟨fun _ m=>decide_eq_true m,?_⟩
  intro i mi
  exact decide_eq_false (fun h=>(List.nodup_append.mp v.grounded.sparse.1).2.2 i h i mi rfl)

theorem feasible [Std.IsLinearOrder P] [OrderedAdd P] :
    ParityGuard.Feasible (desk u g w origin routes).s.g g.M := by
  intro i j out nz
  obtain ⟨b,eq⟩ := cross v i j out nz
  rw [eq] at b
  change 0≤H w i+H w j
  unfold H ParityProgressWitness.height
  grind only

include even

theorem shape (top : Top w k) (m : i∈g.axes) :
    w.sets k i=true ↔ block u w i=grand u+k ∧ i≠bud w k := by
  rw [blockAt v even m,headKey_iff v,cabin_iff]
  have off := (exclusive v top.1).1
  grind

theorem escrow : Escrow sc u (desk u g w origin routes) (marker u w) w := by
  refine ⟨⟨v.layout,⟨v.scope,?_⟩,v.unique,fun _ m=>rootBlock v even m,?_,
    v.real,v.own,?_⟩,v.ff,v.due,⟨fun k m=>(v.strict k m).1,(fun _ h=>nomatch h),
    fun _ _=>rfl,v.dual⟩,fun _ _ _=>rfl⟩
  · exact fun _ m _ _ x y=>sameBlock v m (cabin_iff.mpr (.inl x)) (cabin_iff.mpr (.inl y))
  · intro l m
    have on := gateSide v m
    exact sameBlock v m on.1 on.2
  intro j d ok
  obtain ⟨k,top,rfl,rfl⟩ := markerAt v ok
  exact ⟨budAxis v top.1,topBlock v top,fun _ m=>outside v top m⟩

theorem ports : Ports (desk u g w origin routes) (marker u w) w := by
  refine ⟨?_,?_,?_⟩
  · intro l m
    obtain ⟨k,e,_⟩ := gateTop v m
    exact ⟨_,assigned v e⟩
  · intro j d ok
    obtain ⟨k,top,rfl,rfl⟩ := markerAt v ok
    refine ⟨k,top.1,?_,fun _ m=>shape v even top m⟩
    unfold bud
    split <;> simp
  intro j d ok i _ hi _ hit
  obtain ⟨k,top,rfl,rfl⟩ := markerAt v ok
  change role u g w routes i=reverseRole (role u g w routes (bud w k))
  rw [topIdle v top]
  rcases hit with c|c
  · have e : role u g w routes i=.plus := of_decide_eq_true c
    exact False.elim (disjoint e hi)
  exact c

#print axioms feasible
#print axioms escrow
#print axioms ports
end Reopen
end Exit
end PortChart

