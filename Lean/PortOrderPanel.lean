import PortOrderReceipt
import PortPrimePanel
/-! Physical ordered contact from the initial cold scene, at a common
fall-through PC. The initial receipt covers both contact tests; a strict
second scan or a second event may open a fresh receipt using
`Observed.second`, never assuming a further clock from outside the code. -/
namespace PortOrderPanel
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
open PortDiscoveryWake (Lit front land motion)
open PortPrimePC (Landed fee rest)
open PortPrimeTarget (threshold)
open PortPrimePanel (landAt prefixAt place)
open PortZeroBill (log)
open PortNative (Interior)
open PortOrder (probe detect Observed)
open PortChart.PriceBank (program)
set_option maxHeartbeats 3400000
set_option maxRecDepth 7300
set_option linter.unusedSectionVars false
variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortRosterBootPC.Ready t price D z} {k K i j : Nat} {δ : Lex P}


def resume (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) :=
  landAt a price (probe a.tab)

def lead (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) :=
  prefixAt a price (probe a.tab)

theorem run (a : Recipe .rect (2*k) (4*k+1))
    {prior : PortRosterBootPC.Ready a.tab price D z}
    (h : Init (2*D.N) prior x trees) (wide : 128≤header a.tab)
    (reject ret : Nat) (right gap tail : Program) (pc : x.pc=cursor a price) :
    ∃ y n, Segment (step (body a price reject ret (middle a price
      (lead a price ++ right)) gap tail) D.sc D.u) x y n ∧ n≤fee prior 16 ∧
      y.pc=resume a price ∧ ∃ δ i j bs, Observed prior δ y i j bs := by
  let Q (v : Ctrl F P) := v.pc=resume a price ∧ ∃ δ i j bs,Observed prior δ v i j bs
  have enter : ∀ {v δ i j bs}, Landed prior δ v i j bs → ∃ w,
      Runs D.sc D.u (probe a.tab) v w (16*D.N*packet a.tab D.u.n) ∧
        Q (jump w (resume a price)) := by
    intro v δ i j bs first
    obtain ⟨w,r,d⟩:=detect wide first
    exact ⟨w,r,rfl,δ,i,j,bs,d.relocate _⟩
  have all := PortPrimePC.run a h wide reject ret (resume a price) _ right gap tail pc enter
  unfold resume at all
  rw [place] at all
  exact all

def Post (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (reject ret : Nat)
    (right gap tail : Program) (c deg : Nat) :=
  ∀ (F P : Type) [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    (D : Job F P) (z v : Ctrl F P) (prior : PortRosterBootPC.Ready a.tab price D z)
    (δ : Lex P) (i j : Nat) (bs : Trees), D.reserve=RollRoute.reserve a.tab →
    D.header=header a.tab → v.pc=resume a price → Observed prior δ v i j bs →
    ∃ h : Interior a price reject ret (middle a price (lead a price ++ right))
        gap tail D.sc D.u c deg, h.inside (D.u.m-4) (log prior) v

theorem afterProbe {a : Recipe .rect (2*k) (4*k+1)} {c deg reject ret : Nat}
    {right gap tail : Program} (wide : 128≤header a.tab)
    (h : Post a price reject ret right gap tail c deg) :
    PortPrimeTarget.Post a price reject ret (resume a price) (probe a.tab) right gap tail 16 c deg := by
  intro F P _ _ _ _ _ _ _ _ _ _ D z v prior δ i j bs reserve head init
  obtain ⟨w,r,d⟩:=detect wide init
  refine ⟨w,r,?_⟩
  unfold resume
  rw [place]
  exact h F P D z _ prior δ i j bs reserve head rfl (d.relocate _)

theorem target (impl : ∀ k, 0<k → ∃ (a : Recipe .rect (2*k) (4*k+1))
    (reject ret : Nat) (right gap tail : Program) (c deg : Nat),
    128≤header a.tab ∧ threshold a.tab 16≤c ∧ Post a program reject ret right gap tail c deg) :
    FiveMachine.Goal := by
  refine PortPrimeTarget.target ?_
  intro k hk
  obtain ⟨a,r,t,b,g,l,c,deg,wide,cap,post⟩ := impl k hk
  exact ⟨a,r,t,resume a program,probe a.tab,b,g,l,16,c,deg,wide,cap,afterProbe wide post⟩

#print axioms run
#print axioms afterProbe
#print axioms target
end PortOrderPanel
