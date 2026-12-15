import WordSpotBoundary
import WordFieldReturnLayout
import WordHighCross
import WordFieldReturnShadow

/-! The return's physical Gram table and raw labels establish the rooted
price invariant of a fresh phase. No new materialization is assumed. -/
namespace WordRAM.FieldCPU.Restart
open Lean.Grind WordRAM Ordinary Native ParityCode ForestLine.Executable PortChart.Exit
open PortChart.Exit.RoundState.Rotor
open WordRelative.Source (after Reach)
open WordOrbit.Address (axes)
open PortBill (physical)
open PortController (grand)
open Low32.Chrono
open Low32.Chrono.Tint
open WordRAM.FieldCPU.ContactSeed.Returning (Fresh)
open WordRAM.Native.Bias.Account.Rise (baseOf beginAt)
open WordRAM.Native.Bias.Pay.Cycle (Rooted donor)
open WordRAM.Native.Consult.Track.Flow.Grow (Standing)
open WordRAM.FieldCPU.Gift.Restore (highRows highWidth)
set_option maxHeartbeats 950000
set_option maxRecDepth 9500
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {T : TensorBlocks.Table}
  {b K : Nat} {H : File b}

theorem rooted (en : Enabled T sc u (after c))
    (fresh : Fresh sc u c H (highRows u) (highWidth u) K) :
    ∃ V M, Rooted T sc u (after c) V M (beginAt c) H ∧
      Standing H sc u (after c) V M (beginAt c) (Reentry.origin c) ∧
      Consult.Cross.Light H sc u (after c) V M (beginAt c) (highRows u) (highWidth u) K
        (donor H.main (Reentry.origin c)) (fun _=>0) := by
  obtain ⟨V,M,buf,bank,gram,ledger,fixed,focus⟩:=fresh.paid
  have pos : 0<baseOf c := by unfold baseOf Reentry.size WordRoll.Buckets.shiftEnd WordRoll.Buckets.shiftStart;omega
  have root:=Rooted.seed en bank pos fixed fresh.archive
  have standing:=root.standing en ledger focus fresh.ptr
  exact ⟨V,M,root,standing,Consult.Cross.Light.ofLedger gram standing fresh.metadata.seeded fresh.metadata.mask⟩

#print axioms rooted
end WordRAM.FieldCPU.Restart
