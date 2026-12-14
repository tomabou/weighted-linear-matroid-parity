import PortZeroPrice
import PortClockPositive
import PortZeroJoin

/-! The remaining fixed controller is asked for an invariant only
AFTER its actual first discovery, with the actual adaptive
receipt already recorded. In particular the first clock is not an
external premise and an immediate branch does not pretend to move time. -/
namespace PortPriorityTarget
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical
open TensorBlocks (Table)
open StencilPort (header)
open PortLaneColdLaunch (Init cursor middle)
open RollKernel (Recipe)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortController (join step)
open PortTracked (body)
open PortZero (axisDesk Hold Checked)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7200
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortRosterBootPC.Ready t price D z} {k : Nat}

open PortClockPositive (First effort rest)
open PortLaunch (initialLog)
open PortPrefix (Book Certified Extends size diff spent)
open PortScanTariff (unit)
open PortBill (cost physical)
open PortOuterDebit (put)
open PortResidual (tariff)
open PortLaneActual (task)
open PortScanRecovered (pool)
open PortDispatchLedger (kernel)
open PortDispatchSteps (total)
open BoardCalendar (Sample)
open ParityPrice (Lex)

open PortZeroBill (log saved)
open PortZeroPrice (pay)
open PortChart.PriceBank (program)
open PortNative (Interior)

def threshold (t : Table) := max (PortSeedStage.threshold t) (PortScanTariff.price t 29)

def Post (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (reject ret wake done : Nat)
    (right gap tail : Program) (c deg : Nat) :=
  ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    (D : Job F P) (z y v : Ctrl F P) (prior : PortRosterBootPC.Ready a.tab price D z)
    (trees : Trees), D.reserve=RollRoute.reserve a.tab → D.header=header a.tab →
    First prior trees y v wake done →
    ∃ h : Interior a price reject ret (middle a price (rest a price wake done right)) gap tail
      D.sc D.u c deg, h.inside (D.u.m-4) (log prior) v

variable {a : Recipe .rect (2*k) (4*k+1)} {right gap tail : Program}
    {reject ret wake done c deg : Nat}

theorem forget (wide : 128≤header a.tab) (hc : threshold a.tab≤c)
    (host : Post a price reject ret wake done right gap tail c deg) :
    PortLaneColdTarget.Post a price reject ret (rest a price wake done right) gap tail c deg := by
  intro F P _ _ _ _ _ _ _ _ _ _ D z x prior trees reserve head init
  have seated := PortZeroPC.relocate (PortZeroPC.jumped x (cursor a price)) init wide
  obtain ⟨y,v,j,walk,lim,ready⟩ := PortClockPositive.run a seated wide reject ret wake done right gap tail rfl
  obtain ⟨sys,inside⟩ := host F P D z y v prior trees reserve head ready
  obtain ⟨cert,ext,eq⟩ := saved prior
  have priceOK := pay a prior (Nat.le_trans (Nat.le_max_right _ _) hc) deg
  exact PortZeroJoin.prepend sys D.positive inside cert ext (Nat.lt_of_succ_le (Nat.le_of_eq eq.symm))
    walk (Nat.le_trans lim priceOK)

theorem target (impl : ∀ k, 0<k → ∃ (a : Recipe .rect (2*k) (4*k+1))
    (reject ret wake done : Nat) (right gap tail : Program) (c deg : Nat),
    128≤header a.tab ∧ threshold a.tab≤c ∧ Post a program reject ret wake done right gap tail c deg) :
    FiveMachine.Goal := by
  refine PortLaneColdTarget.target ?_
  intro k hk
  obtain ⟨a,r,t,w,d,b,g,l,c,deg,wide,cap,post⟩ := impl k hk
  exact ⟨a,r,t,rest a program w d b,g,l,c,deg,wide,Nat.le_trans (Nat.le_max_left _ _) cap,
    forget wide cap post⟩

#print axioms forget
#print axioms target
end PortPriorityTarget
