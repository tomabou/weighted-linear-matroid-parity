import WordFieldDonorExchange
import WordHighTape

/-! After the physical balanced pass, execute the actual primary replay,
export, and exact price classifier on one image. The output equality law
has the original donor-query meaning, not a comparison-table premise. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode ParityPrice
open PortChart.Exit.Reopen.Gauge.Device (query)
open PortController (grand)
open WordRelative.Source (after)
open PortChart.Exit.RoundState.Rotor (Cursor)
open WordRAM.Native.Low32.Flat (fromAxis fromCut baseBook axes Index)
open WordRAM.Native.Low32.Ingest (dir)
open WordRAM.Native.Low32.Flat.Balanced (Exact Extend)
open WordRAM.FieldCPU.Gift (Charged)
open WordRAM.Native.Low32.Flat.Main (Config Protected total billOf)
open WordBootAuxCPU (atPC)

set_option linter.unusedSectionVars false
set_option maxRecDepth 8400
set_option maxHeartbeats 2300000

def fromActualTape : List Code :=
  [.execute false WordRAM.Native.Low32.Flat.Balanced.drive,.execute false WordRAM.Native.Low32.Flat.Main.program]++GaugeRelocated.armed

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u}
  {b f p B K r R d : Nat} {C : Codec F f} {I : InputROM b f}
  {σ : State b f} {H A Q : File b} {L : Nat→Nat→Int} {prog : List Code}

theorem classesTape (s : Charged c A Q L R d B) (same : H.main=Q.main)
    (cfg : Config H.env (after c) B (PortBill.physical u.n+1) (grand u) K)
    (inside : atReg H.env .inner (grand u+1:Nat)) (fit : Small b (p+9))
    (balanceAt : prog.getD p (.ordinary .abort)=.execute false WordRAM.Native.Low32.Flat.Balanced.drive)
    (scalarAt : prog.getD (p+1) (.ordinary .abort)=.execute false WordRAM.Native.Low32.Flat.Main.program)
    (classAt : GaugeRelocated.Lines prog (p+2)) :
    ∃ Z J G rank k,Run C I prog (atPC σ H p) (.step (atPC σ Z (p+10))) k ∧
      k≤billOf (after c) (grand u)+17+GaugeRelocated.total (total (after c)) (grand u)+1 ∧
      GaugeRelocated.Ranks Z.main (total (after c)) rank ∧
      WordRAM.Native.Low32.Flat.Balanced.Protected Q.main G (grand u) (PortBill.physical u.n+1) ∧
      Protected G J ∧ Extend G (after c).book (axes (after c)) (PortBill.physical u.n+1) ∧
      Index G (after c).book (axes (after c)) dir (PortBill.physical u.n+1) ∧ GaugeRelocated.FinalFrame J Z.main ∧ Z.aux=H.aux ∧
      atReg Z.env .seen 22 ∧ atReg Z.env .scale (-1) ∧
      ∀ i j,j<(after c).book.cs.length→(after c).book.sets j i=true→
        (rank i=rank ((axes (after c)).length+j) ↔
          (query (baseBook c) (fromCut c j)).target=(query (baseBook c) (fromCut c j)).score (fromAxis c i)) := by
  have rp (i : Nat) (v:i≤9) : Small b (p+i) := fit.down (by omega)
  have p0 : Small b p := fit.down (by omega)
  have nx : next (go σ p)=go σ (p+1) := by simp only [next,go,idx_eq p0]
  have nx2 : next (next (go σ p))=go σ (p+2) := by
    rw [nx]
    simp only [next,go,idx_eq (rp 1 (by decide)), Nat.add_assoc,show (1:Nat)+1=2 by decide]
  have f0 : fetch prog (go σ p)=.execute false WordRAM.Native.Low32.Flat.Balanced.drive := by
    simpa only [fetch,go,idx_eq p0] using balanceAt
  have f1 : fetch prog (next (go σ p))=.execute false WordRAM.Native.Low32.Flat.Main.program := by
    rw [nx];simpa only [fetch,go,idx_eq (rp 1 (by decide))] using scalarAt
  obtain ⟨J,G,k,v,w,path,bill,keep,scalar,geom,idx,src,eq⟩ :=
    WordRAM.Native.Low32.Flat.Main.nativeTape (C:=C) (I:=I) (σ:=go σ p) s same cfg inside f0 f1
  rw [nx2] at path
  let N : File b := {H with main:=J}
  have first : Run C I prog (atPC σ H p) (.step (atPC σ N (p+2))) k := path
  obtain ⟨Y,rank,tail,table,frame,aux,place,scale,classes⟩:=
    GaugeRelocated.armNative (C:=C) (I:=I) (σ:=σ) (H:=N) classAt
      (show Small b (p+2+7) from by simpa only [Nat.add_assoc] using fit)
      (cfg.space.down (by decide)) src cfg.rows cfg.width cfg.neg
  exact ⟨Y,J,G,rank,_,first.append tail,by omega,table,keep,scalar,geom,idx,frame,aux,place,scale,
    fun i j hj on=>exchangeClass (i:=i) (j:=j) eq classes hj on⟩

#print axioms classesTape
end WordRAM.FieldCPU.DonorScan
