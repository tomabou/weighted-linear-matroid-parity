import WordFieldDonorClassSetup
import WordFieldDonorClassTape

namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode ParityPrice
open PortChart.Exit.Reopen.Gauge.Device (query)
open PortController (grand)
open WordRelative.Source (after Reach)
open PortChart.Exit.RoundState.Rotor (Cursor)
open WordRAM.Native.Low32.Flat (fromAxis fromCut baseBook axes Index)
open WordRAM.Native.Low32.Flat.Balanced (Extend)
open WordRAM.Native.Low32.Ingest (dir)
open WordRAM.FieldCPU.Gift (Charged)
open WordRAM.Native.Low32.Flat.Main (settings configure degree total billOf Protected)
open WordBootAuxCPU (atPC)
set_option maxRecDepth 8700
set_option maxHeartbeats 280000
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {T : TensorBlocks.Table}
  {b f d W R width header : Nat} {C : Codec F f} {I : InputROM b f}
  {σ : State b f} {A Q : File b} {L : Nat→Nat→Int}

theorem normalizeTape (re : Reach T sc u (after c)) (legal : u.Legal) (weights : W≤(u.n+2)^d)
    (charged : Charged c A Q L R width (WordRenewRoom.cap u W)) (front back : List Code)
    (phys : WordRAM.Native.Probe.index σ header=PortBill.physical u.n) (grand0 : WordRAM.Native.Probe.index σ 16=grand u)
    (space : Small b (2*WordRAM.Native.Low32.Flat.Main.offset d u.n)) (fit : Small b (front.length+21)) :
    ∃ Z J G rank k,Run C I (front++normalizeCode header d++back) (atPC σ Q front.length)
      (.step (atPC σ Z (front.length+22))) k ∧
      k≤58+8*degree d+(billOf (after c) (grand u)+17+GaugeRelocated.total (total (after c)) (grand u)+1) ∧
      GaugeRelocated.Ranks Z.main (total (after c)) rank ∧
      WordRAM.Native.Low32.Flat.Balanced.Protected Q.main G (grand u) (PortBill.physical u.n+1) ∧
      Protected G J ∧ Extend G (after c).book (axes (after c)) (PortBill.physical u.n+1) ∧
      Index G (after c).book (axes (after c)) dir (PortBill.physical u.n+1) ∧ GaugeRelocated.FinalFrame J Z.main ∧ Z.aux=Q.aux ∧
      atReg Z.env .seen 22 ∧ atReg Z.env .scale (-1) ∧
      ∀i j,j<(after c).book.cs.length→(after c).book.sets j i=true→
        (rank i=rank ((axes (after c)).length+j) ↔
          (query (baseBook c) (fromCut c j)).target=(query (baseBook c) (fromCut c j)).score (fromAxis c i)) := by
  obtain ⟨H,start,cfg,inside,_,main,aux⟩ := configure (C:=C) (I:=I) (σ:=σ) (header:=header) (d:=d) re legal weights charged front
    (fromActual++back) (fit.down (by omega)) phys grand0 space
  have programEq : front++settings header d++(fromActual++back)=front++normalizeCode header d++back := by
    simp only [normalizeCode,List.append_assoc]
  rw [programEq] at start
  obtain ⟨b0,b1,classification⟩:=normalizationPlaced front back header d
  have pc : Small b (front.length+12+9) := fit
  have class' : GaugeRelocated.Lines (front++normalizeCode header d++back) (front.length+12+2) := classification
  obtain ⟨Z,J,G,rank,k,run,fee,table,low,high,ext,idx,frame,gain,bank,neg,exactPrice⟩:=
    classesTape (C:=C) (I:=I) (σ:=σ) (H:=H) charged main cfg inside pc b0 b1 class'
  exact ⟨Z,J,G,rank,(58+8*degree d)+k,start.append run,by omega,table,low,high,ext,idx,frame,
    gain.trans aux,bank,neg,exactPrice⟩

#print axioms normalizeTape
end WordRAM.FieldCPU.DonorScan
