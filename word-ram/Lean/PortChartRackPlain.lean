import PortChartRackEscrow

/-! Plain blocks are precisely individual canonical pairs, not just size-two subsets. Their compressed exterior prices and both physical sides are derived from the installed ledger. -/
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

open ForestLine (mate)
variable {routes : Nat→List Nat} {origin : Lex P}

omit [LE P] [DecidableLE P] in
theorem barePrice (free : headKey w i=none) : H w i=w.p i := by
  have empty (cs : List Nat) (sub : cs⊆w.cs) : depth w.sets w.q cs i=0 := by
    induction cs with
    | nil => rfl
    | cons k ks ih =>
      have no : w.sets k i≠true :=
        fun on=>List.find?_eq_none.mp free k (sub List.mem_cons_self) (cabin_iff.mpr (.inl on))
      rw [depth,ite_eq_right no,ih (fun _ m=>sub (List.mem_cons_of_mem _ m))]
      grind only
  rw [H,ParityProgressWitness.height,empty _ (fun _ m=>m)]
  grind only

omit [Field F] [DecidableEq F] [LE P] [DecidableLE P] [IntModule P] in
theorem indexed (even : u.m%2=0) : i∈ends (graph u) ↔ i/2<grand u := by
  rw [graph,fullLabels u even,List.mem_range]
  have := totalColumns u even
  omega

variable (v : Vault sc u g w) (even : u.m%2=0)
include v

theorem axisReal (mi : i∈ends (graph u)) : i∈g.axes := by
  apply v.layout.order.mem_iff.mpr
  exact List.mem_append_left _ (v.grounded.part.subset mi)

include even

theorem byPair (h : i/2<grand u) (eq : j/2=i/2) : headKey w j=headKey w i := by
  have hh := realGate v (u:=u) (e:=pair (i/2)) (PortLaunch.fullPair even h)
  change headKey w (2*(i/2))=headKey w (2*(i/2)+1) at hh
  have a : j=2*(i/2) ∨ j=2*(i/2)+1 := by omega
  have b : i=2*(i/2) ∨ i=2*(i/2)+1 := by omega
  grind only

theorem byPairBlock (h : i/2<grand u) (eq : j/2=i/2) : block u w j=block u w i := by
  rw [block,block,byPair v even h eq,eq]

theorem cell (free : headKey w i=none) (h : i/2<grand u) (j : Nat) :
    block u w j=block u w i ↔ j/2=i/2 := by
  refine ⟨?_,byPairBlock v even h⟩
  rw [block,block,free]
  cases headKey w j with
  | none => exact fun e=>e
  | some l => change grand u+l=i/2 → _;omega

theorem locus (free : headKey w i=none) (h : i/2<grand u) :
    (desk u g w origin routes).Lone (block u w i) := by
  refine ⟨i,v.grounded.part.subset ((indexed even).mpr h),
    v.grounded.part.subset ((indexed even).mpr (by rw [(ForestLine.partner _).1];exact h)),?_⟩
  intro j _
  change block u w j=block u w i ↔ _
  rw [cell v even free h]
  unfold mate;omega

theorem ownerReal (h : i/2<grand u) : block u w (2*(i/2))=block u w i :=
  byPairBlock v even h (by omega)

theorem plainRole (h : i/2<grand u) (eq : j/2=i/2) :
    role u g w routes i=.plus ↔ role u g w routes j=.plus := by
  rw [plus,plus,byPair v even h eq,eq]

theorem pairIdle (m : i∈g.axes) (free : headKey w i=none)
    (idle : role u g w routes i=.idle) :
    (desk u g w origin routes).PairReady sc i := by
  have h := freeBound v even m free
  have same := (ForestLine.partner i).1
  have off : single g.B (pair (i/2))=false := by
    apply Bool.eq_false_iff.mpr
    intro x
    exact Role.noConfusion (idle.symm.trans (plus.mpr ⟨free,h,x⟩))
  have other : mate i∈ends (graph u) := (indexed even).mpr (by rw [same];exact h)
  refine ⟨m,axisReal v other,byPairBlock v even h same,List.mem_range.mpr h,
    ownerReal v even h,?_,?_⟩
  · change -2≤ForestLine.coeff g.B (i/2) ∧ ForestLine.coeff g.B (i/2)≤2 ∧
      ForestLine.coeff g.B (i/2)≠0
    unfold ForestLine.coeff ParityGrowth.sign
    split <;> decide
  have price : H w i + H w (mate i)=w.p i+w.p (mate i) := by
    rw [barePrice free,barePrice ((byPair v even h same).trans free)]
  change ParityPriceRead.Enc sc (H w i + H w (mate i))
    (ParityRoute.code (ParityGrowth.digit (i/2) (ForestLine.coeff g.B (i/2))) (List.range (grand u)))
  rw [price]
  exact v.ordinary even h off

#print axioms cell
#print axioms locus
#print axioms pairIdle
end Reopen
end Exit
end PortChart

