import WordFieldDonorPreparedImage
import WordGaugeClassTariff

/-! A real charged restart reaches the entry for loading its first cut
on the same command image as all future cut visits. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode ParityPrice
open PortChart.Exit.RoundState.Rotor (Cursor)
open PortChart.Exit.Reopen.Gauge.Device (query)
open PortController (grand)
open WordRelative.Source (after Reach)
open WordRAM.Native.Low32.Flat (axes baseBook fromCut fromAxis)
open WordRAM.FieldCPU.Gift (Charged)
open WordRAM.Native.Low32.Flat.Main (degree total billOf Protected)
open RollKernel (Recipe)
open WordBootAuxCPU (atPC)

set_option linter.unusedSectionVars false
set_option maxRecDepth 8600
set_option maxHeartbeats 2100000

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u}
  {b f d W R w l resume : Nat} {C : Codec F f} {I : InputROM b f} {σ : State b f}
  {A Q : File b} {L : Nat→Nat→Int}

theorem prepare (a : Recipe .rect (2*l) (4*l+1)) (re : Reach a.tab sc u (after c))
    (legal : u.Legal) (weights : W≤(u.n+2)^d)
    (charged : Charged c A Q L R w (WordRenewRoom.cap u W)) (front inlet back : List Code)
    (phys : WordRAM.Native.Probe.index σ (StencilPort.header a.tab)=PortBill.physical u.n)
    (grand0 : WordRAM.Native.Probe.index σ 16=grand u)
    (space : Small b (2*WordRAM.Native.Low32.Flat.Main.offset d u.n)) (fit : Small b (front.length+21)) :
    ∃ Z J G rank k,Run C I (withNormalize a d front inlet resume back) (atPC σ Q front.length)
      (.step (atPC σ Z ((afterNormalize a.tab front d).length))) k ∧
      k≤58+8*degree d+(billOf (after c) (grand u)+17+GaugeRelocated.total (total (after c)) (grand u)+1) ∧
      GaugeRelocated.Ranks Z.main (total (after c)) rank ∧
      WordRAM.Native.Low32.Flat.Balanced.Protected Q.main G (grand u) (PortBill.physical u.n+1) ∧
      Protected G J ∧ GaugeRelocated.FinalFrame J Z.main ∧ Z.aux=Q.aux ∧
      atReg Z.env .seen 22 ∧ atReg Z.env .scale (-1) ∧
      ∀i j,j<(after c).book.cs.length→(after c).book.sets j i=true→
        (rank i=rank ((axes (after c)).length+j) ↔
          (query (baseBook c) (fromCut c j)).target=(query (baseBook c) (fromCut c j)).score (fromAxis c i)) := by
  obtain ⟨tail,loc⟩:=normalizeSuffix a d front inlet resume back
  rw [loc,normalizeLen]
  exact normalizeClass (C:=C) (I:=I) (σ:=σ) re legal weights charged front tail phys grand0 space fit

#print axioms prepare
end WordRAM.FieldCPU.DonorScan
