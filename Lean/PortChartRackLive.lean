import PortChartRackPlain

/-! All reconstructed sources are canonical one-port residual roots. The primitive progress catalogue and the public exterior frame use only genuine post-augmentation data. -/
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

include even

theorem stayIdle (idle : role u g w routes i=.idle)
    (plusX : role u g w routes j=.plus) :
    block u w j≠block u w i := by
  intro eq
  have h := (plus.mp plusX).2.1
  cases key : headKey w i with
  | some k =>
    have e : block u w i=grand u+k := by rw [block,key]
    exact disjoint plusX (eq.trans e)
  | none =>
    rw [liveBase plusX,block,key] at eq
    have side := (plainRole v even h (show i/2=j/2 from eq.symm) (routes:=routes)).mp plusX
    exact Role.noConfusion (idle.symm.trans side)

theorem sourceAxis (on : role u g w routes i=.plus) : i∈g.axes :=
  axisReal v ((indexed even).mpr (plus.mp on).2.1)

theorem rostered : (desk u g w origin routes).s.Enrollment
    (g.axes.filter (fun i=>decide (role u g w routes i=.plus))) := by
  let B := desk u g w origin routes
  have mem : ∀ i,i∈g.axes.filter (fun i=>decide (role u g w routes i=.plus)) ↔
      B.s.g.role i=.plus := by
    intro i
    rw [List.mem_filter,decide_eq_true_eq]
    exact ⟨And.right,fun m=>⟨sourceAxis v even m,m⟩⟩
  refine ⟨mem,?_,fun _ _ _ no=>nomatch no⟩
  intro i
  apply Bool.eq_iff_iff.mpr
  simp only [Book.enroll,Bool.or_eq_true,decide_eq_true_eq,mem]
  simp [B,desk]

variable (seed : Residual sc u g w origin)
include seed

theorem catalogue : (desk u g w origin routes).s.Catalogue sc := by
  let B := desk u g w origin routes
  refine ⟨?_,fun _ _ _ bad=>nomatch bad⟩
  intro i mi
  have on : role u g w routes i=.plus := mi
  obtain ⟨free,h,src⟩ := plus.mp on
  have ord : B.s.g.block i=i/2 := liveBase on
  have one : B.s.Single g.B (i/2) := by
    refine ⟨List.mem_range.mpr h,(ownerReal v even h).trans ord,rfl,
      iff_of_true rfl src,?_,?_⟩
    · intro x hx
      exact (liveBase (show role u g w routes x=.plus from hx.1)).symm.trans hx.2
    intro bad
    exact False.elim (Bool.false_ne_true (bad.symm.trans src))
  change B.s.Card sc (B.s.g.block i)
  rw [ord]
  apply one.card (rostered v even) (x:=i) ⟨on,ord⟩
  intro x hx
  have hit : role u g w routes x=.plus := hx.1
  obtain ⟨none,small,yes⟩ := plus.mp hit
  have m : pair (x/2)∈graph u := PortLaunch.fullPair even small
  have code := (seed _ m yes).2.2.2 x (by change x=2*(x/2) ∨ x=2*(x/2)+1;omega)
  change ParityPriceRead.Enc sc (H w x-origin)
    (ParityRoute.code (ForestPlain.piece g.B x) (List.range (grand u)))
  rw [barePrice none]
  exact code

theorem awake [Std.IsLinearOrder P] [OrderedAdd P] :
    (desk u g w origin routes).LiveState sc := by
  refine ⟨v.grounded.sparse,catalogue v even seed,(fun _ _ _ no=>nomatch no),?_ ,
    Book.freeRoots (fun _ _=>rfl),feasible v,?_,?_⟩
  · intro i m
    exact sourceAxis v even (show role u g w routes i=.plus from of_decide_eq_true m)
  · intro i m
    exact ⟨i,of_decide_eq_true m,rfl⟩
  intro i m idle j plusJ
  exact stayIdle v even (routes:=routes) idle plusJ

#print axioms rostered
#print axioms catalogue
#print axioms awake
end Reopen
end Exit
end PortChart

