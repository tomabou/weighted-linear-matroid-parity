import PortCueFoldReceipt

/-! A paid cue receipt yields a job-free *tail*, not a fresh receipt
for the completed operation. The next actual scan is the only step
that can open a new window for editing. -/
namespace PortCue
open Lean.Grind ParityCode ParityPrice
open PortPrefix (Book)
open PortTrace (Schedule)
open PortBill (lines physical)
open PortChart.Exit (Station Books)
open PortChart.Exit.Sweeper
open ForestLine.Executable
open FiveStoreLayout (record empty)
open PortPivotBook (held)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4600000
set_option maxRecDepth 6800

variable {F P : Type} [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [Std.IsLinearOrder P] [OrderedAdd P] [LT P] [Std.LawfulOrderLT P]
  {u : Input F P} {sc : Scalars P} {f : Frontline F P} {w : Books P}
  {v : Book F P} {s z : FiveStore.Store F} {d : PortLedger.Record}

structure SettledLedger (u : Input F P) (v : Book F P) (d : PortLedger.Record) where
  ledger : Schedule (lines u.m u.n) (physical u.n) v.log
  record : ledger.record=d
  tail : FreeTail ledger

def sweptBook (u : Input F P) (f : Frontline F P) (v : Book F P) :=
  append v (packets (donorList (physical u.n) f (deck f (order f))) (deck f (order f)))

theorem payWindow (h : Station sc u f w) (p : Plays (physical u.n) s (deck f (order f)) z)
    (prior : Invoiced u v d) (old : held u.n v s) (low : FiveStore.width s<FiveBound.width u.n)
    (tracked : ActiveClaims f.desk f.mark (v.log.edits.foldl record empty)) :
    SpentCue u f v z d ∧
      Nonempty (SettledLedger u (sweptBook u f v) d) ∧
      ActiveClaims f.desk f.mark ((sweptBook u f v).log.edits.foldl record empty) := by
  let es := deck f (order f)
  let bs := packets (donorList (physical u.n) f es) es
  have pay := payActual h p prior.ledger prior.slot.receipt prior.slot.clean old low tracked.forget
  obtain ⟨_,_,visits,_⟩ := groupedExact h p
  obtain ⟨raw,post⟩ := tracked.forget.continue (F:=F) (bs:=bs) (PortOwnership.single _ _)
    (fun g m=>batchRules h p g m)
  have allowed := appendLayout prior.ledger.layout raw
  have counted : FiveRoundsWork.Visits (physical u.n) f.desk.s.g.block [] (prior.slot.pivot.jobs++bs) := by
    rw [prior.slot.clean,List.nil_append]
    exact visits
  let next := schedule prior.ledger prior.slot.receipt counted allowed
  refine ⟨prior.record ▸ pay,⟨⟨next,prior.record,afterBook prior.slot bs _ counted allowed⟩⟩,?_⟩
  change ActiveClaims f.desk f.mark ((v.log.edits++bs.map (opcode F)).foldl record empty)
  rw [List.foldl_append]
  exact activeAfter h (allLegal p) tracked

#print axioms payWindow
end PortCue
