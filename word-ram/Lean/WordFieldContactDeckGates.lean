import WordFieldContactDeckOrder
import PortChartContactFoundation
namespace WordRAM.FieldCPU.ContactSeed.CardWords
open Lean.Grind ParityCode ForestLine.Executable
open PortChart.Exit
open PortChart.Exit.RoundState.Rotor (Cursor)
open WordRAM.Native.Low32.Chrono.Tint.Alumni (src)
open WordRAM.Native.Low32.Chrono.Tint.Archive (tail count)
open WordRAM.Native.Low32.Flat (fromCut)
open ParityPeelPass (Gate inside)
set_option maxHeartbeats 900000
set_option maxRecDepth 8500
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {j : Nat}

theorem realizedGates (a : (src c).Contact sc u) :
    (tail c (count c)).map (src c).board.active=(src c).board.oldGates++(src c).board.newGates := by
  rw [exactDeck,List.map_append]
  change _++(src c).board.new.map (src c).board.active=
      (src c).board.old.map (src c).board.gate++(src c).board.new.map (src c).board.active
  congr 1
  apply List.map_congr_left
  intro k hk
  exact ParityConnectSlots.retained a.annotation.scan hk

theorem gateZone (a : (src c).Contact sc u) (hj : j<count c) :
    ∀i,inside ((src c).board.active (fromCut c j)) i ↔
      (src c).ledger.zones (src c).front.desk.vacant (fromCut c j) i=true := by
  have m : fromCut c j∈(src c).board.old++(src c).board.new := by
    rw [←exactDeck c]
    rw [←nextSlot c (count c) hj]
    exact List.getElem_mem _
  exact (ParityConnectSlots.carried (a.annotation.scan.ports _ m)).same

#print axioms realizedGates
#print axioms gateZone
end WordRAM.FieldCPU.ContactSeed.CardWords
