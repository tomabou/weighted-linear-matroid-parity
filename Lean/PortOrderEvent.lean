import PortOrderMarket
/-! Probe the actual current ordinary chart in shelf order, PP before PI. -/
namespace PortOrder
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read physical
open PortChart.Replay (hop hopRun jumped)
open PortPivot (phase2 lead trail)
open PortBill (physical)
open PortLaunch.Records (base ptr)
open TensorBlocks (Table)
open StencilPort (header)
open PortScanArena (Arena)
open ParityPriceDigits (count)
open PortRoster (Slot)
open ParityGuard (Role)
open ForestLine.Executable (Desk)
open FiveScanIndex (Tree items depth)
open PortRecordBank (Trees)
open PortScanTariff (packet)
open PortZero (lanes audience root)
set_option maxHeartbeats 2200000
set_option maxRecDepth 6700
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z v : Ctrl F P} {u : Input F P} {t : Table}
    {i j k l n m h b d s p q N R : Nat}

open PortChart.Replay (Untouched)
open PortFreshBank (Space)
open PortRole (bank Words)
open PortClockShift (code)
open PortRecordBank (top)

open PeelArray (Block)
variable {xs ys : List Nat}
variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
    {sc : Scalars P} {D : Job F P} {a : Desk F P} {trees : Trees}

open PortController (span)
variable {row : Bool} {φ : Role}

variable [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]

open PortRole (Plan task)
open PortScanArena (Protected)
open PortRecordStart (Banks Payload)
open PortZero (Queue Market Hold)

open PortLaunch (orderedR orderedC canonicalAxes)
open PortRecordBank (start)
open PortDeadlineMerge (key)
open PortZero (Account Encoding)
open BoardCalendar (Sample)
open FiveStore (Store eval)
open StencilRelink (Buffer)
open FiveBound (width)
open StencilStartup (directory)
variable [DecidableEq P] {s : Store F}


def probe (t : Table) := wires t ;;ₚ PortZero.immediate t

theorem event (sc : Scalars P) (wide : 128≤header t) (h : Plan t D R a x)
    (m : Manifest t D.u D.d x) (o : Order D a) (v : a.LiveState sc)
    (dir : a.Oriented) (b : Banks x D.u.n R (base t D) (task D a) trees)
    (data : Buffer t s D.N (width D.u.n) (directory t D.u.n) (tape x))
    (cells : ∀ i∈a.shelf.rows,∀ j∈a.shelf.cols, a.shelf.M i j=eval s i j) :
    ∃ y,Runs sc D.u (probe t) x y (16*D.N*packet t D.u.n) ∧ Bridge D.u.n R x y ∧
      PortZero.answer y=(PortZero.post a).map (PortScanLift.edge (base t D)) := by
  obtain ⟨w,r,g⟩:=wire sc wide h m o b.pointer
  obtain ⟨y,e,f,exactAnswer⟩ := PortZero.execute
    (g.toBridge.account wide h o dir data cells) v (g.market o v dir b) g.queue
  refine ⟨y,(r.seq e).mono ?_,g.toBridge.hold f,exactAnswer⟩
  have p : 68≤packet t D.u.n := by unfold packet;omega
  have hp := Nat.mul_le_mul_left D.N p
  have d : a.shelf.axes.length≤D.N := by
    rw [← o.all.length_eq,List.length_range];exact D.dim
  have dp := Nat.mul_le_mul_right (packet t D.u.n) d
  have n : 64≤D.N := by unfold Job.N;have := D.positive;omega
  rw [Nat.mul_assoc];omega

#print axioms event
end PortOrder
