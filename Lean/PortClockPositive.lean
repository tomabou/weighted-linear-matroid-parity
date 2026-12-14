import PortClockArrival
import PortZeroRenewed

/-! Unconditional real startup to first contact, including the
postclock rebuild and re-scan in the same fixed program. -/
namespace PortClockPositive
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart
open TensorBlocks (Table)
open StencilPort (header)
open RollKernel (Recipe)
open PortLaneColdLaunch (Init cursor middle)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortController (join step)
open PortTracked (body)
open PortZero (axisDesk)
open PortResidual (period)
open PortSeedStage (threshold)
open PortLaunch.Records (base ptr)
set_option maxHeartbeats 2400000
set_option maxRecDepth 7500
set_option linter.unusedSectionVars false

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {x y z v : Ctrl F P} {t : Table} {trees : Trees} {D : Job F P} {price : Cmd}
  {prior : PortRosterBootPC.Ready t price D z} {k : Nat}
open PortClockShift (Fired fire fireRun)
open PortLaneActual (task)
open PortZero (positiveCmd positiveRun)

theorem run (a : Recipe .rect (2*k) (4*k+1))
    {prior : PortRosterBootPC.Ready a.tab price D z}
    (h : Init (2*D.N) prior x trees) (wide : 128≤header a.tab)
    (reject ret wake done : Nat) (right gap tail : Program) (pc : x.pc=cursor a price) :
    ∃ (y v : Ctrl F P) (i : Nat), Segment (step (body a price reject ret (middle a price
      (rest a price wake done right)) gap tail) D.sc D.u) x v i ∧
      i≤effort prior ∧ First prior trees y v wake done := by
  refine PortClockRelay.run a h wide reject ret wake done (positiveCmd a.tab) right gap tail pc ?_
  intro v e bs f
  obtain ⟨w,i,j,r,g,h',m,p,q⟩ := positiveRun wide f.toRenew
  exact ⟨w,r,arrive f g h' m p q done⟩

theorem first (a : Recipe .rect (2*k) (4*k+1)) (reject ret wake done : Nat) (right gap tail : Program)
    (ht : D.header=header a.tab) (wide : 128≤header a.tab) (hc : threshold a.tab≤c) (deg : Nat)
    (start : PortTracked.Start a.tab price D x) :
    ∃ (w y v : Ctrl F P) (prior : PortRosterBootPC.Ready a.tab price D w) (trees : Trees) (steps : Nat),
      Segment (step (body a price reject ret (middle a price
        (rest a price wake done right)) gap tail) D.sc D.u) x v steps ∧
      steps≤period a c deg D.u.n+effort prior ∧ First prior trees y v wake done := by
  obtain ⟨w,z,prior,trees,i,walk,b,initial⟩ := PortLaneColdLaunch.enter a reject ret
    (rest a price wake done right) gap tail ht wide hc deg start
  have init := PortZeroPC.relocate (PortZeroPC.jumped z (cursor a price)) initial wide
  obtain ⟨y,v,j,r,l,final⟩ := run a init wide reject ret wake done right gap tail rfl
  exact ⟨w,y,v,prior,trees,j+i,join walk r,by omega,final⟩

#print axioms run
#print axioms first

end PortClockPositive
