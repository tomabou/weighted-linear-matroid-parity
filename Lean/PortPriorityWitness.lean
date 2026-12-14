import PortPriorityTarget
/-! Post-debit normalized discovery certificate, independent of whether
the clock advanced or the cold action was already due. The physical
receipt retains the cap used by that particular branch. -/
namespace PortPriorityWitness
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

abbrev Paid (prior : PortRosterBootPC.Ready t price D z) (δ : Lex P) (x : Ctrl F P) :=
  Prepared t D.u D.d (labels D) (log prior) (PortScanRecovered.start D) x
    (roster D) (prior.toSorted.sample.s.tick δ) (pool z t D) prior.opened.schedule.record

structure Seen (prior : PortRosterBootPC.Ready t price D z) (δ : Lex P) (x : Ctrl F P)
    (i j : Nat) : Prop where
  prepared : Paid prior δ x
  session : Ticking prior δ x
  arena : Arena t D.u (z.index 2) x
  signed : Signed D x
  silent : δ=0 ∨ Silent prior
  timed : (note prior).timed D.sc=some δ
  date : δ=0 ∨ (0<δ ∧ prior.toSorted.sample.timed D.sc=some δ)
  live : (pulse prior δ).LiveState D.sc
  noMeet : (pulse prior δ).meet=none
  discover : (pulse prior δ).discover=some (i,j)
  zero : PortClipVacant.Zero (FiveStore.eval (PortScanRecovered.start D)) (pool z t D)
  high : x.index 97=z.index 2+24*D.N

theorem subNull (x : Lex P) : x-0=x := by
  have a : -(0:Lex P)=0 := (AddCommMonoid.add_zero _).symm.trans
    (AddCommGroup.neg_add_cancel _)
  rw [AddCommGroup.sub_eq_add_neg,a,AddCommMonoid.add_zero]

theorem unchanged (a : Desk F P) : a.bump 0=a := by
  have price : ParityGuard.advance a.s.g 0=a.s.g := by
    have f : (fun i=>ParityGuard.move (a.s.g.role i) (a.s.g.h i) 0)=a.s.g.h := by
      funext i;cases a.s.g.role i <;>
        simp only [ParityGuard.move,subNull,AddCommMonoid.add_zero]
    rw [ParityGuard.advance,f]
  rw [Desk.bump,ForestLine.Executable.Book.bump,price,subNull]

theorem tickZero (q : BoardCalendar.Log F P) : q.tick 0=q := by
  rw [BoardCalendar.Log.tick,unchanged]

theorem shiftZero (f : Frontline F P) : f.shift 0=f := by
  rw [Frontline.shift,unchanged]

theorem debit (h : Active prior δ x) : Paid prior δ x := by
  obtain ⟨⟨a,b,c,d,e,f,g⟩,l,m,s⟩ := h
  exact ⟨⟨a,b,c,d,e,f,g⟩,l,m,s⟩

#print axioms debit
#print axioms shiftZero
end PortPriorityWitness
