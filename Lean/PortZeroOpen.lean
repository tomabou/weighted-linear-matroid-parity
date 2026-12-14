import PortZeroStrip
import PortZeroGate
import PortZeroRetain

/-! Load the certified physical launch state without a new setup
hypothesis. This uses the real receipt's sorted tree order but the
desk's own order for targets. -/
namespace PortZero
open Lean.Grind ParityCode ParityMachine
open PortChart hiding key read
open PortChart.PriceBank (regs ptrs lex read)
open ParityPrice (Lex)
open FiveScanIndex (Tree items depth)
open PortIndexPhysical (Resident)
open PortDeadlineMerge (key)
open PortIndexThreshold (limit)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
variable {F P : Type} {x y z : Ctrl F P} {i j k n m r : Nat}
  {t l q : Tree Nat Nat} {b : Nat→Nat}

open StencilPort (header)
open StencilRelink (Buffer)
open PortScanArena (Arena Protected)
open PortBill (physical)
open StencilStartup (directory)
open FiveBound (width)
open TensorBlocks (Table)
open FiveStore (Store eval)
variable {tab : Table} {s : Store F} {row : Bool} {R : Nat}
    {u : Input F P}

open ForestLine.Executable (Desk Shelf)
open PortLaunch.Records (ptr)
open ParityGuard (Role covered)
variable {p : Nat} {a : Desk F P}

open BoardCalendar (Sample)
open PortRecordBank (Trees top start labels tag)
open PortRecordStart (Banks)
open PeelArray (Block)
variable [Field F] [IntModule P] [LE P] [DecidableLE P]
    {sample : Sample F P} {trees : Trees}

open PortScanTariff (packet)
variable [DecidableEq F] [DecidableEq P] [LT P] [Std.IsLinearOrder P]
  [Std.LawfulOrderLT P] [OrderedAdd P] {sc : Scalars P}

open PortLaunch (Sorted desk actual roleRead readExact partition)
open PortPivot (phase2 root_lt resumeH atRoot rootCost clock phase2_passive low_labels)
open PortController (nonbasis)
open SinglePortStart (ordinaryLabels units)
open ParityLayout (dc)
open ParityGuard (Role)
variable {D : Job F P}

open PortLaunch.Records (base)
open PortCold (Prepared)
variable {price : Cmd} {prior : PortRosterBootPC.Ready tab price D z}

theorem launchOriented (h : Sorted tab D z) : (axisDesk tab D z).Oriented := by
  have bid : PortLaunch.bid D.u D.sc z=D.d := PortLaunch.exactBid h.fresh.signed
  have eq (i : Nat) : (axisDesk tab D z).s.g.pos i=
      decide (i∈(axisDesk tab D z).shelf.rows) := by
    rw [startupRows h]
    change decide (i∈(phase2 D.u (PortLaunch.bid D.u D.sc z)).B)=_
    rw [bid]
  constructor
  · intro i m;rw [eq,decide_eq_true m]
  intro i m
  have ne : i∉(axisDesk tab D z).shelf.rows := fun l=>Shelf.noCross h.valid.sparse l m
  rw [eq,decide_eq_false ne]

theorem account (h : Prepared prior x trees) (wide : 128≤header tab) :
    Account tab D.u (z.index 2) (panel D) (axisDesk tab D z) (base tab D) x := by
  have exactM : ∀ i j,eval (panel D) i j=(axisDesk tab D z).shelf.M i j := by
    intro i j;rw [panel,FiveStore.initial_exact,startupCell prior.toSorted]
  refine ⟨wide,h.arena,h.chart.first.resident.buffer,?_,?_,?_⟩
  · rw [Nat.mul_assoc,←Nat.pow_two]
    exact Nat.mul_le_mul_left _ (FiveBound.width_cover D.u.n)
  · intro i m
    exact Nat.lt_of_lt_of_le (List.mem_range.mp ((full prior.toSorted).mem_iff.mpr m)) D.dim
  exact encoding (sample:=prior.toSorted.sample) h.heap (launchOriented prior.toSorted)
    (fun i _ j _=>exactM i j)

theorem sizeAt (h : Prepared prior x trees) :
    depth (trees true true)≤PortDeadlineBudget.height (physical D.u.n) := by
  apply Nat.le_trans (h.heap.bank true true).height
  apply Nat.succ_le_succ
  apply FiveIndexCost.monotone
  apply Nat.le_trans (List.length_filter_le _ _)
  have size : prior.toSorted.sample.shot.task.xs.length=PortController.span D.u := by
    have same := (prior.toSorted.sample.perm.trans (full prior.toSorted).symm).length_eq
    rw [List.length_range] at same
    exact same
  rw [size]
  exact Nat.le_trans D.dim (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide : 0<64) D.positive))

theorem limits (h : Prepared prior x trees) :
    40*D.N+11+(1+pathCost tab D.u.n (trees true true) (countLow D))≤
      D.N*packet tab D.u.n := by
  have d := sizeAt h
  have le : salary tab D.u.n (trees true true)+8≤packet tab D.u.n := by
    unfold salary packet PortScanTariff.readFee;omega
  have p : 68≤packet tab D.u.n := by unfold packet;omega
  have m := D.m
  have n := D.positive
  have count : countLow D+48*D.u.n≤D.N := by unfold countLow Job.N;omega
  have charged := Nat.mul_le_mul_right (packet tab D.u.n) count
  rw [Nat.add_mul] at charged
  have baseFee := Nat.mul_le_mul_left (48*D.u.n) p
  have cap := Nat.mul_le_mul_left (countLow D) le
  change 40*(64*D.u.n)+11+(1+(_*(_+8)+1))≤_
  omega

#print axioms account
#print axioms limits
end PortZero
