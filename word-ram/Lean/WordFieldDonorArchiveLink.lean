import WordFieldDonorStampedPivot
import WordGaugeArchiveChain

/-! Connect the physical donor token to the archive's exact selector.
The archive uses a one-based compact axis; the old raw coordinate
continues to be used for finite-field row and column addressing. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open ForestLine.Executable
open PortChart.Exit
open PortChart.Exit.Reopen.Gauge
open PortChart.Exit.Reopen.Gauge.Heritage (selector)
open PortController (span)
open PortChart.Exit.RoundState.Rotor (Cursor)
open WordRelative.Source (contactAt after)
open WordRAM.Native.Low32.Flat (fromAxis fromCut baseBook)
open WordRAM.Native.Low32.Chrono.Tint.Archive (Chain finder winner)
open WordRAM.Native.Low32.Ingest (dir)

set_option maxRecDepth 8400
set_option maxHeartbeats 2100000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {b f j i d N : Nat} {xs : List Nat}

theorem token_eq (h : finder c xs j=some i)
    (mapped : d=(Compact.axis (PortController.span u) (baseBook c)).put i) :
    winner c xs j=d+1 := by
  rw [winner,h]
  exact congrArg dir mapped.symm

theorem token_of_alias (h : finder c xs j=some i)
    (mapped : fromAxis c d=i) :
    winner c xs j=d+1 := by
  apply token_eq h
  change (Compact.axis (PortController.span u) (baseBook c)).get d=i at mapped
  rw [←mapped,(Compact.axis (PortController.span u) (baseBook c)).encode]

variable {C : Codec F f} {I : InputROM b f} {σ : State b f} {H : File b} {pr : List Code}

open WordRAM.Native.Low32 (Const)
open WordRAM.Native.Low32.Chrono.Tint.Archive (archiveCmd Delta)

theorem archiveAfter (lay : fetch pr σ=.execute false archiveCmd) (current : Chain H.main N c xs (j+1))
    (cfg : Const H.env) (full : atReg H.env .terms N) (cut : atReg H.env .ti j)
    (stamped : atReg H.env .tj (d+1:Nat))
    (choice : finder c xs j=some i) (axisEq : fromAxis c d=i) :
    ∃ g n,Run C I pr ⟨σ,H⟩ (.step ⟨next σ,{H with main:=g}⟩) n ∧
      n≤5+600*N ∧ Delta H.main g j ∧ Chain g N c (xs++[fromCut c j]) j := by
  have exactToken : atReg H.env .tj (winner c xs j) := by
    rw [token_of_alias choice axisEq];exact stamped
  exact Chain.step current cfg full cut exactToken lay

theorem archiveOld (lay : fetch pr σ=.execute false archiveCmd) (current : Chain H.main N c xs (j+1))
    (cfg : Const H.env) (full : atReg H.env .terms N) (cut : atReg H.env .ti j)
    (stamped : atReg H.env .tj 0) (choice : finder c xs j=none) :
    ∃ g n,Run C I pr ⟨σ,H⟩ (.step ⟨next σ,{H with main:=g}⟩) n ∧
      n≤5+600*N ∧ Delta H.main g j ∧ Chain g N c (xs++[fromCut c j]) j := by
  have exactToken : atReg H.env .tj (winner c xs j) := by
    rw [winner,choice]
    exact stamped
  exact Chain.step current cfg full cut exactToken lay

#print axioms archiveAfter
#print axioms archiveOld
end WordRAM.FieldCPU.DonorScan
