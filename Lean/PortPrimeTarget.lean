import PortPrimeFee
import PortZeroJoin

/-! Fixed-program reduction after the real first mutation and its
second set of four calendars. The only additional command is an
explicitly executed consumer, not an unconstrained jump or host edit. -/
namespace PortPrimeTarget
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
open PortBill (physical)
open ParityPrice (Lex)
open PortRole (Primed prime primeRun)
open PortDiscoveryWake (Lit front land motion)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortRosterBootPC.Ready t price D z} {k K i j : Nat} {δ : Lex P}
open PortLaunch (initialLog)
open PortPrefix (Book Certified Extends size diff spent)
open PortBill (cost)
open PortResidual (tariff)
open PortDispatchLedger (kernel)
open PortDispatchSteps (total)
open PortZeroBill (note log saved)
open PortPrimePC (Landed fee rest)
open PortChart.PriceBank (program)
open PortNative (Interior)

def threshold (t : Table) (K : Nat) :=
  max (PortSeedStage.threshold t) (PortScanTariff.price t (82+K))

def Post (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (reject ret done : Nat)
    (op : Cmd) (right gap tail : Program) (K c deg : Nat) :=
  ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    (D : Job F P) (z v : Ctrl F P) (prior : PortRosterBootPC.Ready a.tab price D z)
    (δ : Lex P) (i j : Nat) (bs : Trees), D.reserve=RollRoute.reserve a.tab →
    D.header=header a.tab → Landed prior δ v i j bs →
    ∃ w, Runs D.sc D.u op v w (K*D.N*packet a.tab D.u.n) ∧
      ∃ h : Interior a price reject ret (middle a price (rest a price op done right))
        gap tail D.sc D.u c deg, h.inside (D.u.m-4) (log prior) (jump w done)

variable {a : Recipe .rect (2*k) (4*k+1)} {c deg reject ret done : Nat} {op : Cmd}
    {right gap tail : Program}

theorem forget (wide : 128≤header a.tab) (hc : threshold a.tab K≤c)
    (host : Post a price reject ret done op right gap tail K c deg) :
    PortLaneColdTarget.Post a price reject ret (rest a price op done right) gap tail c deg := by
  intro F P _ _ _ _ _ _ _ _ _ _ D z x prior trees reserve head init
  have seated := PortZeroPC.relocate (PortZeroPC.jumped x (cursor a price)) init wide
  let Q (v : Ctrl F P) := ∃ h : Interior a price reject ret
      (middle a price (rest a price op done right)) gap tail D.sc D.u c deg,
      h.inside (D.u.m-4) (log prior) v
  obtain ⟨v,j,walk,lim,sys,inside⟩ := PortPrimePC.run a seated wide reject ret done op right gap tail
    rfl (K:=K) (Q:=Q) (fun {v δ i j bs} w=>host F P D z v prior δ i j bs reserve head w)
  obtain ⟨cert,ext,eq⟩ := saved prior
  have priceOK := PortPrimeFee.pay a prior (K:=K) (Nat.le_trans (Nat.le_max_right _ _) hc) deg
  exact PortZeroJoin.prepend sys D.positive inside cert ext (Nat.lt_of_succ_le (Nat.le_of_eq eq.symm))
    walk (Nat.le_trans lim priceOK)

theorem target (impl : ∀ k, 0<k → ∃ (a : Recipe .rect (2*k) (4*k+1))
    (reject ret done : Nat) (op : Cmd) (right gap tail : Program) (K c deg : Nat),
    128≤header a.tab ∧ threshold a.tab K≤c ∧ Post a program reject ret done op right gap tail K c deg) :
    FiveMachine.Goal := by
  refine PortLaneColdTarget.target ?_
  intro k hk
  obtain ⟨a,r,t,d,cmd,b,g,l,K,c,deg,wide,cap,post⟩ := impl k hk
  exact ⟨a,r,t,rest a program cmd d b,g,l,c,deg,wide,Nat.le_trans (Nat.le_max_left _ _) cap,
    forget wide cap post⟩

#print axioms forget
#print axioms target

end PortPrimeTarget
