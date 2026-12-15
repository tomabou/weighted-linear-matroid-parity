import PortChartGaugeJoining
import PortChartCorresponds

/-! The birth word is computed by filtering the current physical axes. The actual catalogue bend supplies its normalized signed node; only used digits, not arbitrary off-range owners, are transported. -/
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

namespace Stack
open ForestLine.Executable (Frontline)
open Sweeper (Pass Clear)
variable {xs : List Nat}

open ForestChain (Node Good)
variable {ls : List Nat} {A₁ A₂ : Nat→Prop} {σ : Nat→Int}

theorem repoint (n : Node Nat ls A₁) (normal : n.Normal σ)
    (step : ∀j∈ls,A₁ j→A₂ j) :
    ∃m : Node Nat ls A₂,m.live=n.live ∧ m.tag=n.tag ∧ m.Normal σ := by
  have good (x : Nat) (on : n.live x) : Good ls σ A₂ (n.tag x) := by
    have z := normal x on
    refine ⟨z.live,?_,z.small⟩
    intro j ne
    obtain ⟨used,mem,sign⟩ := z.used j ne
    exact ⟨step _ mem used,mem,sign⟩
  exact ⟨⟨n.live,n.tag,fun x on=>(good x on).foot,n.sep⟩,rfl,rfl,good⟩

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
variable (base : OpenPhase sc u s w)
    (fork : Fork base.base.armed.ready.live.family x y c)
    (fr : s.desk.shelf.Fresh (s.desk.tag c t b)) (stem : s.desk.s.before c=some r)

include base fork fr stem

theorem childWord (corr : Corresponds u s.desk) (hit : s.desk.meet=some (x,y)) :
    Heritage.SignedNode sc u (s.desk.clip c t b).shelf.B (w.folder s.desk c t b)
      (extend s.desk w c routes) (Desk.spare w.cs) := by
  let a := s.desk
  have v := base.base.armed.ready.live
  obtain ⟨A,n,z⟩ := v.book.pack (b:=v.family) rfl fork (v.found hit).2.1
  have step : ∀j∈a.s.ls,A j→place (w.folder a c t b) (Desk.spare w.cs) j := by
    intro j m active
    have axis := corr.labels ▸ m
    have pair := PortLaunch.fullPair (u:=u) base.even (List.mem_range.mp axis)
    have live : 2*j∈a.shelf.axes := Desk.realAxis
      (base.base.armed.ready.table.part.subset (bothEnds pair).1)
    have here := (z.area j).mp active
    rw [corr.owner j axis] at here
    rw [place,(bornData (w:=w) fr stem).1,area,decide_eq_true_eq]
    exact .inr ⟨live,here⟩
  have nz : a.s.before c≠none := by rw [show a.s.before c=some r from stem];simp
  obtain ⟨m,live,tag,normal⟩ := repoint n (z.normal nz) step
  rw [Heritage.SignedNode,←corr.labels]
  refine ⟨m,?_,?_,?_⟩
  · intro i
    rw [live,z.names,extend,ite_eq_left rfl,bornLabel v]
  · have same : (s.desk.clip c t b).shelf.B=s.desk.shelf.B :=
      (ForestLine.Executable.Shelf.basis (s:=a.shelf) (d:=a.tag c t b)).1
    rw [same,←corr.sign]
    exact normal
  intro i active
  rw [live] at active
  have keep := (z.names i).mp active
  have axis := v.bound i keep.1
  have birth₀ := base.base.escrow.ledger.prices i keep.1
  rw [tag,newAnchor base fork fr stem,oldHeight w fr axis]
  rw [show H w i=a.s.g.h i from birth₀.symm]
  exact z.price i active

omit [DecidableEq P] fr in
theorem childPresent : ∃i,i∈extend s.desk w c routes (Desk.spare w.cs) := by
  have v := base.base.armed.ready.live
  obtain ⟨sender,member,parent⟩ := fork.root
  have pr : s.desk.s.prev (s.desk.s.g.block c.neck)=some r := parent.trans stem
  have off := (v.book.parent _ _ sender pr).2.2.1
  refine ⟨c.neck,?_⟩
  rw [extend,ite_eq_left rfl,bornLabel v]
  refine ⟨v.book.candidate sender,member,.inr ?_⟩
  intro e
  exact off ((congrArg s.desk.s.g.role e).symm.trans sender)

theorem born (corr : Corresponds u s.desk) (hit : s.desk.meet=some (x,y)) :
    Settled sc u (s.desk.clip c t b).shelf (w.folder s.desk c t b)
      (extend s.desk w c routes) (Desk.spare w.cs) := by
  have v := base.base.armed.ready.live
  refine ⟨⟨?_,childPresent base fork stem,childWord base fork fr stem corr hit⟩,?_⟩
  · intro i m
    rw [extend,ite_eq_left rfl,bornLabel v] at m
    rw [(bornData (w:=w) fr stem).1,area,decide_eq_true_eq]
    exact .inr ⟨v.bound i m.1,m.2.1⟩
  intro i inn ex
  rw [extend,ite_eq_left rfl,bornLabel v]
  exact exposedBorn base fork fr stem inn ex

#print axioms childWord
#print axioms born
end Stack
end Gauge
end Reopen
end Exit
end PortChart

