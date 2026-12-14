import PortEpochCensusLoop
set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace PortEpoch.Census
open Lean.Grind ParityCode ParityMachine ParityRectRun
open PortChart hiding physical Word
open PortChart.Replay (Untouched hop hopRun jumped)
open PortGauge.Reroll (Quiet loReg hiReg control)
open PortGauge.Form (Raw)
open PortBill (physical)
open TensorBlocks (Table)
open StencilPort (header)
open ParityDefect (defect single)
open PortController (grand span)
open PortChart.Exit (graph Harvest rack)
open PortGauge.Trim (Region)
open ParityPriceDigits (count)
set_option maxHeartbeats 2500000
set_option maxRecDepth 5200
set_option linter.unusedSectionVars false
variable {F P : Type} {x y z : Ctrl F P} {t : Table} {X N i j k l H G : Nat}
    {rs : List Nat} {u : Input F P}

variable [Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] {sc : Scalars P}


open ParityBud (ends)

theorem occurs (ev : u.m%2=0) :
    (2*j,2*j+1)∈graph u ↔ j<grand u := by
  have full : ends (graph u)=List.range (span u):=PortController.fullLabels u ev
  have lim:=PortController.totalColumns u ev
  constructor
  · intro e
    have h:2*j∈ends (graph u):=ParityTight.ends_iff.mpr ⟨_,e,.inl rfl⟩
    rw [full,List.mem_range] at h
    omega
  intro hd
  have q:2*j∈ends (graph u):=by rw [full,List.mem_range];omega
  obtain ⟨e,me,touch⟩:=ParityTight.ends_iff.mp q
  obtain ⟨k,rfl⟩:=PortPivot.aligned ev e me
  change 2*j=2*k ∨ 2*j=2*k+1 at touch
  have eq : j=k:=by omega
  subst j
  exact me

theorem splitBit {B : List Nat}
    (e : 2*j∈rs ↔ 2*j∈B) (o : 2*j+1∈rs ↔ 2*j+1∈B) :
    bit rs (2*j+1)=bit rs (2*j) ↔ single B (2*j,2*j+1)≠true := by
  by_cases h : 2*j∈B <;> by_cases h' : 2*j+1∈B <;> simp [bit,single,e,o,h,h']

variable [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
    {h : Harvest F P}

theorem correct (a : h.Contact sc u) :
    Whole (rack h.board).rows (grand u) ↔ defect h.board.B' (graph u)=0 := by
  have pair : ∀k,(2*k,2*k+1)∈graph u →
      (bit (rack h.board).rows (2*k+1)=bit (rack h.board).rows (2*k) ↔
      single h.board.B' (2*k,2*k+1)≠true):=by
    intro k m
    exact splitBit (a.vault.realRow (ParityTight.ends_iff.mpr ⟨_,m,.inl rfl⟩))
      (a.vault.realRow (ParityTight.ends_iff.mpr ⟨_,m,.inr rfl⟩))
  rw [defect,List.length_eq_zero_iff,List.filter_eq_nil_iff]
  constructor
  · intro h₁ e me
    obtain ⟨k,rfl⟩:=PortPivot.aligned a.phase.even _ me
    exact (pair _ me).mp (h₁ _ ((occurs a.phase.even).mp me))
  intro h₁ k hk
  have m:=(occurs a.phase.even).mpr hk
  exact (pair k m).mpr (h₁ _ m)

#print axioms occurs
#print axioms correct
end PortEpoch.Census

