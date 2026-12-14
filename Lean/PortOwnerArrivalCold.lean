import PortOwnerArrivalPromote
import PortFreshControlBound
import PortEpochCleanFree

namespace PortOwnerView.Arm
open Lean.Grind ParityCode ParityPrice ParityMachine ParityRectRun
open PortChart hiding physical
open PortBill (physical)
open PortChart.Exit (Books Turnstile)
open PortChart.Exit.Station (forgetKey)
open PortGauge.Trim.Yard (vault)
open PortGauge.Trim.Yard.Files (rootCell tail)
open PortGauge.Trim.Yard.Files.Repair.Rise (Slotted)
open PortFreshBank (Stored)
open PortSeat (Locator)
open ForestLine.Executable (Desk Frontline)
open TensorBlocks (Table)
open PortShadow (Signed)
open PortDeep (Exact)
open BoardWalk (Legs)
open PortEpoch.Physical.Reader.Clean (Available)
local notation "coldStripe" => PortEpoch.Physical.Reader.Clean.stripe
open PortEpoch.Physical.Door (locker)
open PortGauge.Reroll (control)
open StencilPort (header)
set_option maxRecDepth 7800
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
variable {t : Table} {sc : Scalars P} {u : Input F P} {R S r γ p k : Nat}
  {x y z m : Ctrl F P} {s : FiveStore.Store F} {rr : PortRoster.Roster}
  {w : Books P} {start : Desk F P} {org : Frontline F P} {d : Desk F P}
  {ds : Nat→Option Nat} {f past : Nat→Nat} {routes : Nat→List Nat} {stock bill : List Nat} {xs : Legs}

theorem Arrival.cold (h : Arrival t u R S r γ p k xs stock rr s x z y w f past routes org.desk d org.mark ds bill)
    (trim : Trimmed y m u.n R) (wide : 128≤header t) (floor : control t u.n+17≤R)
    (old : Available t u R x (forgetKey w k)) :
    Available t u R m (forgetKey w k) := by
  have hn:=Nat.lt_of_lt_of_le h.plan.space.legal.1 h.plan.space.legal.2
  have sp:=PortGauge.Trim.Yard.Files.space hn h.data.short R
  have lo:=sp.nonzero
  have hi:=sp.upper
  have big:=Nat.mul_le_mul_left (physical u.n) lo
  rw [Nat.mul_comm (physical u.n) 64] at big
  have ctrl:=PortFreshBank.controlWide t u.n wide
  have physicalHi (i : Nat) (l : coldStripe u.n R≤i) (j : i<coldStripe u.n R+physical u.n) :
      m.index i=x.index i := by
    unfold PortEpoch.Physical.Reader.Clean.stripe at l j
    refine (trim.indices _ ?_ ?_).trans ((h.frame.full hn _ (by omega)).trans
      (h.moved.keep _ (by omega) (.inl (by omega))))
    · unfold PortGauge.Trim.Yard.Files.Repair.spare rootCell tail
      omega
    unfold locker
    omega
  refine ⟨old.toDense.move physicalHi,?_⟩
  refine (trim.indices _ ?_ ?_).trans ((h.frame.keep _ ?_ (.inl ?_)).trans
    ((h.moved.keep _ (by omega) (.inl (by omega))).trans old.pointer))
  · unfold PortGauge.Trim.Yard.Files.Repair.spare rootCell
    omega
  · unfold locker
    omega
  · unfold Redirect.kept
    omega
  unfold PortScanArena.mark
  omega

theorem Arrival.low (h : Arrival t u R S r γ p k xs stock rr s x z y w f past routes org.desk d org.mark ds bill)
    (trim : Trimmed y m u.n R) (i : Nat) (low : i<10 ∨ 49≤i)
    (range : i≤PortFreshBank.top t u+1) : m.index i=x.index i := by
  have hn:=Nat.lt_of_lt_of_le h.plan.space.legal.1 h.plan.space.legal.2
  have sp:=PortGauge.Trim.Yard.Files.space hn h.data.short R
  have hi:=sp.upper
  have lo:=sp.nonzero
  have bound:=h.plan.arena.above
  refine (trim.indices _ ?_ ?_).trans ((h.frame.keep _ ?_ (.inl ?_)).trans
    (h.moved.keep _ (by omega) (.inl (by omega))))
  · unfold PortGauge.Trim.Yard.Files.Repair.spare rootCell
    omega
  · unfold locker
    omega
  · unfold Redirect.kept
    omega
  unfold PortScanArena.mark
  omega

theorem Arrival.band (h : Arrival t u R S r γ p k xs stock rr s x z y w f past routes org.desk d org.mark ds bill)
    (trim : Trimmed y m u.n R) (i : Nat) (lo : 49≤i)
    (hi : i<PortScanArena.mark u.n R) : m.index i=x.index i := by
  have hn:=Nat.lt_of_lt_of_le h.plan.space.legal.1 h.plan.space.legal.2
  have sp:=PortGauge.Trim.Yard.Files.space hn h.data.short R
  have upper:=sp.upper
  have pos:=sp.nonzero
  refine (trim.indices _ ?_ ?_).trans ((h.frame.keep _ ?_ (.inl hi)).trans
    (h.moved.keep _ (.inr (by omega)) (.inl (by unfold PortScanArena.mark at hi;omega))))
  · unfold PortGauge.Trim.Yard.Files.Repair.spare rootCell
    unfold PortScanArena.mark at hi
    omega
  · unfold locker
    unfold PortScanArena.mark at hi
    omega
  unfold Redirect.kept
  omega

theorem Arrival.trimReadyPacked (sc : Scalars P)
    (h : Arrival t u R S r γ p k xs stock rr s x z y w f past routes org.desk d org.mark ds bill)
    (mk : k∈w.cs) (cut : w.q k=0) (app : Turnstile sc u org (forgetKey w k))
    (axes : ∀i∈org.desk.shelf.axes,i∈start.shelf.axes)
    (loc : Locator x u.n R) (deep : Exact u.n R x start w) (signed : Signed u.n R x start w)
    (wide : 128≤header t) (floor : control t u.n+17≤R)
    (old : Available t u R x (forgetKey w k)) (empty : x.result=[]) (slot : Slotted u.n w f) :
    ∃ m,Runs sc u (settleCuts t) y m (settleCutsFee u.n) ∧
      Promoted t u R S r γ p k xs stock rr s m w f past routes org.desk d org.mark ds ∧
      Available t u R m (forgetKey w k) ∧ m.result=[] ∧
      Slotted u.n (forgetKey w k) f ∧ Trimmed y m u.n R := by
  obtain ⟨m,run,done,trim⟩:=h.trimReadyFramed sc mk cut app axes loc deep signed
  exact ⟨m,run,done,h.cold trim wide floor old,trim.result.trans (h.frame.res.trans (h.moved.res.trans empty)),
    PortGauge.Trim.Yard.Files.Repair.Remove.survive slot k,trim⟩

#print axioms Arrival.cold
#print axioms Arrival.trimReadyPacked
end PortOwnerView.Arm
