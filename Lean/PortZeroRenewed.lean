import PortZeroKnown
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

open PortClockShift (Renew)
open ParityPrice (Lex)
variable {δ : Lex P}

theorem positiveRun (wide : 128≤header tab) (h : Renew prior δ x trees) :
    ∃ y i j, Runs D.sc D.u (positiveCmd tab) x y (3*D.N*packet tab D.u.n) ∧
      Hold x y ∧ Renew prior δ y trees ∧ (pulse prior δ).discover=some (i,j) ∧
      y.index 92=ptr (base tab D) i ∧ y.index 42=ptr (base tab D) j := by
  have b := h.active.resident.banks.manifest
  have a := knownCheck wide h b.mate D.offer.col
  have c := knownCheck wide h b.top D.offer.row
  obtain ⟨y,r,f,out⟩ := (a.thenTry (c.thenTry (bandAfter wide h))) x (.id x)
  rw [orderAfter prior δ] at out
  obtain ⟨⟨i,j⟩,found⟩ := Option.ne_none_iff_exists'.mp (opened h)
  refine ⟨y,i,j,r.mono ?_,f,f.renew wide h,found,?_⟩
  · rw [Nat.mul_assoc]
    have := singleCap h
    omega
  rw [found] at out
  unfold answer pair at out
  split at out
  · contradiction
  simpa only [Option.map_some,Option.some.injEq,PortScanLift.edge,Prod.mk.injEq] using out

#print axioms positiveRun
end PortZero
