import WordGaugeScalarComplete
import WordGaugeClassArmed
import WordFieldDonorLoop

/-! The actual narrow and primary producers' exchange law becomes the
native donor loop's query law after exact classification. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode ParityPrice
open PortChart.Exit.Reopen (tip)
open PortChart.Exit.Reopen.Gauge.Spine (depths)
open PortChart.Exit.Reopen.Gauge.Device (query)
open PortController (grand)
open WordRelative.Source (after)
open PortChart.Exit.RoundState.Rotor (Cursor)
open WordRAM.Native.Low32.Flat (fromAxis fromCut baseBook axes)
open WordRAM.Native.Low32.Flat.Main (Exchange total)

set_option maxRecDepth 8300
set_option maxHeartbeats 1850000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u}
  {v : Nat→Nat→Nat} {p : Nat→Int} {r : Nat→Nat} {i j : Nat}

theorem exchangeClass (exchange : Exchange sc u c v p)
    (classes : ∀i<total (after c),∀j<total (after c),
      r i=r j ↔ (∀d<grand u,v i d=v j d) ∧ p i=p j)
    (hj : j<(after c).book.cs.length)
    (on : (after c).book.sets j i=true) :
    r i=r ((axes (after c)).length+j) ↔
      (query (baseBook c) (fromCut c j)).target=(query (baseBook c) (fromCut c j)).score (fromAxis c i) := by
  obtain ⟨inAxis,iff⟩:=exchange i j hj on
  dsimp only at iff
  have left : i<total (after c) := by unfold total;omega
  have right : (axes (after c)).length+j<total (after c) := by unfold total;omega
  rw [classes i left ((axes (after c)).length+j) right,←iff]
  unfold query
  dsimp only
  grind only

#print axioms exchangeClass
end WordRAM.FieldCPU.DonorScan
