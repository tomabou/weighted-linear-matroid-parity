import PortClockRelay
import PortZeroCodes

/-! What reaches the branch target. The original positive packet
is retained as evidence, but the actual discovery is re-searched
using current, two-root-first desk priority. -/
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
open PortClockShift (Renew chosenTime pair)
open PortZero (Hold pulse positiveCmd)

structure Contact (prior : PortRosterBootPC.Ready t price D z) (v : Ctrl F P)
    (e : Nat×Nat) (bs : Trees) (i j : Nat) : Prop where
  origin : ∃ w, Fired prior e w bs ∧ Hold w v
  built : Renew prior (chosenTime prior e) v bs
  ids : pair v=PortLaneProofBill.orient (task prior) e
  hit : (pulse prior (chosenTime prior e)).discover=some (i,j)
  left : v.index 92=ptr (base t D) i
  right : v.index 42=ptr (base t D) j

def Arrived (prior : PortRosterBootPC.Ready t price D z) (v : Ctrl F P) :=
  ∃ e bs i j, Contact prior v e bs i j

abbrev rest (a : Recipe .rect (2*k) (4*k+1)) (price : Cmd) (wake done : Nat)
    (right : Program) := PortClockRelay.rest a price wake done (positiveCmd a.tab) right

abbrev effort (prior : PortRosterBootPC.Ready t price D z) :=
  PortClockRelay.effort prior (3*D.N*packet t D.u.n)

abbrev First (prior : PortRosterBootPC.Ready t price D z) (trees : Trees)
    (y v : Ctrl F P) (wake done : Nat) :=
  PortClockRelay.Phase prior trees y v wake done (Arrived prior)

theorem arrive {e : Nat×Nat} {bs : Trees} {i j : Nat}
    (h : Fired prior e x bs) (g : Hold x v)
    (r : Renew prior (chosenTime prior e) v bs)
    (m : (pulse prior (chosenTime prior e)).discover=some (i,j))
    (a : v.index 92=ptr (base t D) i) (b : v.index 42=ptr (base t D) j)
    (done : Nat) : Arrived prior (jump v done) := by
  have copy : Hold v (jump v done) := ⟨fun _ _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl,rfl⟩
  have same := g.trans copy
  refine ⟨e,bs,i,j,⟨x,h,same⟩,r.relocate done,?_,m,a,b⟩
  unfold PortClockShift.pair
  rw [same.above (i:=106) (by decide),same.above (i:=107) (by decide)]
  exact h.endpoints

#print axioms arrive

end PortClockPositive
