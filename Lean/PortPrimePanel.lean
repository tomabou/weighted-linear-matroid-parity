import PortPrimeTarget

/-! Specialize the launch to a fall-through continuation. No dummy
operation, assumed extra charge, or address equation is needed. -/
namespace PortPrimePanel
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
open PortPrimeTarget (threshold)

def landAt (a : Recipe .rect (2*k) (4*k+1)) (price op : Cmd) :=
  land a price (motion a.tab) + (prime a.tab ;;ₚ op).size + 1

def prefixAt (a : Recipe .rect (2*k) (4*k+1)) (price op : Cmd) :=
  front a price (motion a.tab) ++ PortNativePC.codeSite (land a price (motion a.tab))
    (prime a.tab ;;ₚ op) (landAt a price op)

theorem address (a : Recipe .rect (2*k) (4*k+1)) (price op : Cmd) :
    cursor a price + (prefixAt a price op).length = landAt a price op := by
  rw [prefixAt,List.length_append,←Nat.add_assoc,PortDiscoveryWake.address,
    PortNativePC.codeSite,List.length_append,List.length_singleton,
    Cmd.length,←Nat.add_assoc];rfl

theorem place (a : Recipe .rect (2*k) (4*k+1)) (price op : Cmd) (right : Program) :
    rest a price op (landAt a price op) right = prefixAt a price op ++ right := by
  simp only [rest,PortPrimePC.suffix,prefixAt,List.append_assoc]

def Post (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (reject ret : Nat)
    (right gap tail : Program) (c deg : Nat) :=
  ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    (D : Job F P) (z v : Ctrl F P) (prior : PortRosterBootPC.Ready a.tab price D z)
    (δ : Lex P) (i j : Nat) (bs : Trees), D.reserve=RollRoute.reserve a.tab →
    D.header=header a.tab → v.pc=landAt a price skip → Landed prior δ v i j bs →
    ∃ h : Interior a price reject ret (middle a price (prefixAt a price skip ++ right))
        gap tail D.sc D.u c deg, h.inside (D.u.m-4) (log prior) v

theorem afterPanel {a : Recipe .rect (2*k) (4*k+1)} {c deg reject ret : Nat}
    {right gap tail : Program} (h : Post a price reject ret right gap tail c deg) :
    PortPrimeTarget.Post a price reject ret (landAt a price skip) skip right gap tail 0 c deg := by
  intro F P _ _ _ _ _ _ _ _ _ _ D z v prior δ i j bs reserve head init
  refine ⟨v,(Runs.skip D.sc D.u v).mono (by simp),?_⟩
  rw [place]
  exact h F P D z _ prior δ i j bs reserve head rfl (init.relocate _)

theorem target (impl : ∀ k, 0<k → ∃ (a : Recipe .rect (2*k) (4*k+1))
    (reject ret : Nat) (right gap tail : Program) (c deg : Nat),
    128≤header a.tab ∧ threshold a.tab 0≤c ∧ Post a program reject ret right gap tail c deg) :
    FiveMachine.Goal := by
  refine PortPrimeTarget.target ?_
  intro k hk
  obtain ⟨a,r,t,b,g,l,c,deg,wide,cap,post⟩ := impl k hk
  exact ⟨a,r,t,landAt a program skip,skip,b,g,l,0,c,deg,wide,cap,afterPanel post⟩

#print axioms address
#print axioms place
#print axioms afterPanel
#print axioms target

end PortPrimePanel
