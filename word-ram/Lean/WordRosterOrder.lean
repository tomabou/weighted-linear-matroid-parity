import WordSalaryClose
namespace WordRAM.Native.Low32
open WordWide (lit multiple table)
open Ordinary Lean.Grind ParityCode ParityPrice WordRelative
open ForestLine.Executable PortChart.Exit PortChart.Exit.Chronicle PortChart.Exit.RoundState.Rotor
open PortChart.Exit.Reopen.Gauge.Word (Low Shadow)
open WordOrbit.Raw (Within LowBank)
open PortController (grand)
set_option maxHeartbeats 2800000
set_option maxRecDepth 6500
set_option linter.unusedSectionVars false

variable {P F : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {sc : Scalars P} {u : Input F P} 
  {b i j n m r k t : Nat} {ρ : Env b} {h old : Mem b} {v s : Int}
  {α β γ : Nat→Int}


namespace Salary
open PortController (span totalColumns)
open WordOrbit
open WordSize (now)
open WordOrbit.Address (axes)
open Reopen Reopen.Gauge Reopen.Gauge.Stack
open ParityGuard (Role move)
variable {x y z : Sheet F P} {a : Ready sc u x} {D E G : PortLedger.Record} {bill : Bill}
    {T : TensorBlocks.Table}

variable {dir send : Nat→Nat} {w : Books P} {L : List Nat}
    {o : Nat} {h' : Mem b}
open WordOrbit.Raw (changed)






namespace Roster
open Ingest (Config Incoming Same bit)
open PortEpoch.Physical.Sparse (reals hitCuts)
open WordOrbit.Packed (flip)
open Source (contactAt)
open ParityConnectGate (turn swapGate popLength)
open ParityBud (ends pop)
open ParityPeelPass (Gate)
open ParityBare (stay)
variable {H : Harvest F P} {B : List Nat} {routes : Nat→List Nat}

def hits (H : Harvest F P) (k : Nat) := (H.board.R++H.board.Z).any (H.ledger.sets k)
def touched (H : Harvest F P) := H.ledger.cs.filter (hits H)
def stable (H : Harvest F P) := H.ledger.cs.filter (fun k=> !(hits H k))
def mark (H : Harvest F P) (k i : Nat) := decide (H.ledger.sets k i=H.ledger.sets k (H.ledger.link k).1)

theorem paid (r : H.Restart sc u routes) (m : k∈H.ledger.cs) :
    hits H k=true ↔ (H.ledger.link k).1∈H.walk :=
  PortEpoch.Physical.Sparse.paid r.contact r.busy (PortEpoch.Physical.Sparse.rearrange r.contact) m

theorem order (r : H.Restart sc u routes) :
    H.board.new.reverse=touched H ∧ H.board.old.reverse=stable H := by
  constructor
  · change (H.ledger.cs.reverse.filter
      (fun k=>decide ((H.ledger.link k).1∈H.walk ∧ H.ledger.q k≠0))).reverse=_
    rw [List.filter_reverse,List.reverse_reverse]
    apply List.filter_congr
    intro j mj
    have ne : H.ledger.q j≠0:=by
      intro eq;exact (r.contact.paid _ mj).2 (by change H.ledger.q j≤0;rw [eq];exact Std.le_refl _)
    rw [Bool.eq_iff_iff,decide_eq_true_iff,paid r mj]
    exact and_iff_left ne
  change (H.ledger.cs.reverse.filter (fun k=>decide ((H.ledger.link k).1∉H.walk))).reverse=_
  rw [List.filter_reverse,List.reverse_reverse]
  apply List.filter_congr
  intro j mj
  rw [Bool.eq_iff_iff,decide_eq_true_iff,←paid r mj]
  cases hits H j <;>decide

theorem partition (r : H.Restart sc u routes) :
    (reserve H.board).cs=touched H++stable H := by
  change (H.board.old++H.board.new).reverse=_
  rw [List.reverse_append,(order r).1,(order r).2]

theorem count (r : H.Restart sc u routes) :
    (reserve H.board).cs.length=H.ledger.cs.length :=
  r.contact.annotation.rosterOrder.length_eq

theorem fee (r : H.Restart sc u routes) (mk : k∈H.ledger.cs) :
    k∈H.board.new ↔ hits H k = true := by
  rw [←List.mem_reverse,(order r).1,touched,List.mem_filter]
  exact and_iff_right mk

theorem signed (a : H.Contact sc u) (m : k∈H.ledger.cs)
    (z : i∈H.front.desk.shelf.axes) :
    (H.board.gate k).mark i = mark H k i := by
  have g:=(a.phase.base.escrow.toNetwork.gateway H.walk m).2.2.2.1 i
  rw [H.ledger.oldZone (a:=H.front.desk) z] at g
  exact Bool.eq_iff_iff.mpr (g.trans decide_eq_true_iff.symm)

theorem sides (a : H.Contact sc u) (m : k∈H.ledger.cs)
    (l : j∈H.ledger.cs) :
    if j=k then (H.board.gate k).mark (H.ledger.link j).1=true ∧
      (H.board.gate k).mark (H.ledger.link j).2=false
    else (H.board.gate k).mark (H.ledger.link j).1=(H.board.gate k).mark (H.ledger.link j).2 := by
  have v:=a.phase.base.escrow.toNetwork
  have b:=v.own _ m _ l
  rw [signed a m (v.axes l).1,signed a m (v.axes l).2]
  unfold mark
  split
  next eq=>subst j;have ne:=(b.mpr rfl).symm;simp [ne]
  next ne=>
    have eq:=Decidable.byContradiction (fun e=>ne (b.mp e).symm)
    rw [eq]

#print axioms partition
#print axioms sides

end Roster
end Salary
end WordRAM.Native.Low32

