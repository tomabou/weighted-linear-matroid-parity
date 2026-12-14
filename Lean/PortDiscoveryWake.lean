import PortDiscoveryFee
import PortArmAwaken
/-! Raw labels, the new directory and the first genuine desk mutation
are all obtained by the code. The common continuation starts at the
physically next instruction, with no unresolved jump-address equation. -/
namespace PortDiscoveryWake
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

open PortClockPositive (First effort)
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


open PortZeroBill (note log strict saved normal immediate)

open PortClockShift (Silent Ticking Active chosenTime)
open PortZero (pulse)
open PortScanRecovered (labels roster)
open PortWalkPath (Prepared)
open PortScanArena (Arena)
open PortLaunch.Records (ptr base)
open ForestLine.Executable (Frontline Desk)
open PortLaunch (frontline)
variable {δ : Lex P} {i j : Nat}

open PortPriorityWitness (Seen tickZero shiftZero debit)
open PortClockPositive (Contact)
open PortRecordStart (Payload)
open PortZero (moved)
variable {v : Ctrl F P} {wake done : Nat} {e : Nat×Nat}

open PortPriorityDecode (Captured)
open PortClip (capture)
open PortNativePC (codeSite)
variable {reject ret : Nat} {right gap tail : Program}

open PortDiscoveryPC (atCapture)
open PortDiscoveryFee (allowance extra)
open PortClip (Risen awaken awakening)
open PortClockShift (pair)

def Lit (prior : PortRosterBootPC.Ready t price D z) (δ : Lex P) (x : Ctrl F P) (i j : Nat) :=
  ∃ y,Captured prior δ y i j ∧ Risen prior δ y x i j

def motion (t : Table) := PortArm.Seed.program t ;;ₚ awakening t

def land (a : Recipe .rect (2*k) (4*k+1)) (price c : Cmd) :=
  atCapture a price+(PortDiscoveryPC.localCode c).size+1

def front (a : Recipe .rect (2*k) (4*k+1)) (price c : Cmd) :=
  PortDiscoveryPC.lead a price ++ PortDiscoveryPC.site a price c (land a price c)

theorem address (a : Recipe .rect (2*k) (4*k+1)) (price c : Cmd) :
    cursor a price+(front a price c).length=land a price c := by
  rw [front,List.length_append,←Nat.add_assoc,PortDiscoveryPC.address,
    PortDiscoveryPC.site,codeSite,List.length_append,List.length_singleton,
    Cmd.length,←Nat.add_assoc];rfl

theorem run (a : Recipe .rect (2*k) (4*k+1))
    {prior : PortRosterBootPC.Ready a.tab price D z}
    (h : Init (2*D.N) prior x trees) (wide : 128≤header a.tab)
    (reject ret : Nat) (right gap tail : Program) (pc : x.pc=cursor a price) :
    ∃ y j, Segment (step (body a price reject ret (middle a price
      (front a price (motion a.tab) ++ right)) gap tail) D.sc D.u) x y j ∧
      j≤allowance prior ∧ y.pc=land a price (motion a.tab) ∧
      ∃ δ i j,Lit prior δ y i j := by
  refine PortDiscoveryPC.run a h wide reject ret (land a price (motion a.tab)) (motion a.tab)
    right gap tail pc (fee:=extra D.u.n) (Q:=fun y=>∃ δ i j,Lit prior δ y i j) ?_
  intro v δ i j w
  obtain ⟨u,r,b⟩ := awaken w.seen w.pair
  exact ⟨u,r,δ,i,j,v,w,b.relocate _⟩

#print axioms run
end PortDiscoveryWake
