import PortOwnerPromoted
import PortOwnerGate
import PortOwnerAwakeNet

namespace PortOwnerView.Arm
open Lean.Grind ParityCode ParityPrice ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Exit (Books Turnstile)
open PortChart.Exit.Reopen (bud tip)
open PortChart.Exit.Station (forgetKey)
open PortGauge.Trim.Yard (vault)
open PortFreshBank (Stored)
open PortSeat (Locator table handle)
open ForestLine.Executable (Desk Frontline)
open TensorBlocks (Table)
open PortShadow (Signed)
open PortDeep (Exact)
open BoardWalk (Legs)
set_option maxRecDepth 7800
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
variable {t : Table} {sc : Scalars P} {u : Input F P} {R S r γ p k : Nat}
  {x y z : Ctrl F P} {s : FiveStore.Store F} {rr : PortRoster.Roster}
  {w : Books P} {start : Desk F P} {org : Frontline F P} {d : Desk F P}
  {ds : Nat→Option Nat} {f past : Nat→Nat} {routes : Nat→List Nat} {stock bill : List Nat} {xs : Legs}

theorem Arrival.trimReadyFramed (sc : Scalars P)
    (h : Arrival t u R S r γ p k xs stock rr s x z y w f past routes org.desk d org.mark ds bill)
    (mk : k∈w.cs) (cut : w.q k=0)
    (app : Turnstile sc u org (forgetKey w k))
    (axes : ∀i∈org.desk.shelf.axes,i∈start.shelf.axes)
    (loc : Locator x u.n R) (deep : Exact u.n R x start w) (signed : Signed u.n R x start w) :
    ∃ m,Runs sc u (settleCuts t) y m (settleCutsFee u.n) ∧
      Promoted t u R S r γ p k xs stock rr s m w f past routes org.desk d org.mark ds ∧ Trimmed y m u.n R := by
  have net := h.view.network app.escrow.toNetwork app.table
  have hn:=Nat.lt_of_lt_of_le h.plan.space.legal.1 h.plan.space.legal.2
  have lo:64≤physical u.n:=by unfold physical;omega
  have far:=Nat.mul_le_mul_left (physical u.n) lo
  rw [Nat.mul_comm (physical u.n) 64] at far
  have top:= (PortGauge.Trim.Yard.Files.space hn h.data.short R).upper
  have locator:Locator y u.n R:=loc.transport (fun i a b=>
    (h.frame.full hn i (by unfold table at a;omega)).trans
      (h.moved.keep i (.inr (by unfold table at a;omega))
        (.inl (by unfold handle at b;omega))))
  have vals:=h.frame.val.trans h.moved.val
  have good:Exact u.n R y org.desk (forgetKey w k) := by
    intro i mi
    have old:=PortDeep.trim cut deep axes i mi
    unfold PortDeadlineMerge.key at old ⊢
    rw [vals]
    exact old
  have funds:Signed u.n R y d (forgetKey w k) := by
    intro i mi
    rw [h.view.shelf] at mi
    have old:=signed i (axes i mi)
    unfold PortDeadlineMerge.key at old ⊢
    rw [vals]
    exact old
  have bound : ∀i∈(forgetKey w k).cs,bud w i<physical u.n := by
    intro i mi
    have b:=net.axes mi
    apply h.plan.bound
    unfold bud
    split
    · exact b.2
    exact b.1
  exact h.toHanded.promoteFramed sc mk net (by rcases h.site with h|h <;> omega) locator bound good funds

theorem Arrival.trimReady (sc : Scalars P)
    (h : Arrival t u R S r γ p k xs stock rr s x z y w f past routes org.desk d org.mark ds bill)
    (mk : k∈w.cs) (cut : w.q k=0)
    (app : Turnstile sc u org (forgetKey w k))
    (axes : ∀i∈org.desk.shelf.axes,i∈start.shelf.axes)
    (loc : Locator x u.n R) (deep : Exact u.n R x start w) (signed : Signed u.n R x start w) :
    ∃ m,Runs sc u (settleCuts t) y m (settleCutsFee u.n) ∧
      Promoted t u R S r γ p k xs stock rr s m w f past routes org.desk d org.mark ds := by
  obtain ⟨m,run,done,_⟩ := h.trimReadyFramed sc mk cut app axes loc deep signed
  exact ⟨m,run,done⟩

#print axioms Arrival.trimReadyFramed
#print axioms Arrival.trimReady
end PortOwnerView.Arm
