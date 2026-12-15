import WordFieldDonorArchiveLink
import PortChartGaugeReentry

/-! Identify the numerical tray during and after the concrete archive
sweep. The compact traversal order is the actual heritage order. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM ParityCode
open PortChart.Exit (reserve rack)
open PortChart.Exit.Reopen.Gauge (visit)
open PortChart.Exit.Reopen.Gauge.Heritage (post archive appended selector)
open PortChart.Exit.RoundState.Rotor (Cursor)
open WordRelative.Source (contactAt)
open WordRAM.Native.Low32.Flat (fromCut baseBook)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain more tail finder)

set_option maxHeartbeats 1900000
set_option maxRecDepth 8300

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {b N j : Nat} {h : Mem b} {xs : List Nat}

theorem moreNext (c : Cursor sc u) (xs : List Nat) (j : Nat) :
    (more c (xs++[fromCut c j])).tray=
      visit (baseBook c) (selector (contactAt c).x.harvest) (more c xs).tray (fromCut c j) := by
  unfold more
  rw [appended]
  rfl

theorem moreOld (no : finder c xs j=none) :
    (more c (xs++[fromCut c j])).tray=(more c xs).tray := by
  rw [moreNext]
  unfold visit
  unfold finder at no
  rw [no]

theorem moreComplete (endAt : Chain h N c xs 0) :
    (more c xs).tray=post (contactAt c).x.harvest (contactAt c).x.routes := by
  have h := endAt.order
  simp [tail] at h
  rw [←h]
  rfl

#print axioms moreNext
#print axioms moreComplete
end WordRAM.FieldCPU.DonorScan
