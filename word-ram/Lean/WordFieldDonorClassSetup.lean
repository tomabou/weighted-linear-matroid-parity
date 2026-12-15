import WordFieldDonorClassSource
import WordGaugeScalarConfig

/-! Actual restart price setup: dimensions read from the live ordinary
field header and archived IX16, bounded fixed-degree prices computed
natively, then exact full-price classification on that same program. -/
namespace WordRAM.FieldCPU.DonorScan
open Lean.Grind WordRAM Ordinary Native ParityCode ParityPrice
open PortChart.Exit.Reopen.Gauge.Device (query)
open PortController (grand)
open WordRelative.Source (after Reach)
open PortChart.Exit.RoundState.Rotor (Cursor)
open WordRAM.Native.Low32.Flat (fromAxis fromCut baseBook axes)
open WordRAM.FieldCPU.Gift (Charged)
open WordRAM.Native.Low32.Flat.Main (settings configure degree offset total billOf Protected)
open WordBootAuxCPU (atPC)


set_option linter.unusedSectionVars false
set_option maxRecDepth 8700
set_option maxHeartbeats 210000

def normalizeCode (header d : Nat) := settings header d++fromActual

theorem normalizationPlaced (front back : List Code) (header d : Nat) :
    let pr:=front++normalizeCode header d++back
    pr.getD (front.length+12) (.ordinary .abort)=.execute false WordRAM.Native.Low32.Flat.Balanced.drive ∧
    pr.getD (front.length+13) (.ordinary .abort)=.execute false WordRAM.Native.Low32.Flat.Main.program ∧
    GaugeRelocated.Lines pr (front.length+14) := by
  let lead:=front++settings header d
  let start : List Code := [.execute false WordRAM.Native.Low32.Flat.Balanced.drive,.execute false WordRAM.Native.Low32.Flat.Main.program]
  have len : lead.length=front.length+12 := by rw [List.length_append];rfl
  have eq : front++normalizeCode header d++back=lead++(start++GaugeRelocated.armed++back) := by
    simp only [normalizeCode,fromActual,lead,start,List.append_assoc]
  intro pr
  have readAt (j : Nat) :
      pr.getD (front.length+12+j) (.ordinary .abort)=
        (start++GaugeRelocated.armed++back).getD j (.ordinary .abort) := by
    change (front++normalizeCode header d++back).getD _ _=_
    rw [eq]
    simp only [List.getD,List.getElem?_append_right (show lead.length≤front.length+12+j by omega),len,Nat.add_sub_cancel_left]
  refine ⟨readAt 0,readAt 1,⟨?_⟩⟩
  intro j hj
  rw [show front.length+14+j=front.length+12+(2+j) by omega,readAt]
  rw [List.append_assoc,List.getD,List.getElem?_append_right (show start.length≤2+j by change 2≤2+j;omega)]
  simp only [show start.length=2 from rfl,Nat.add_sub_cancel_left]
  rw [List.getElem?_append_left (show j<GaugeRelocated.armed.length from hj)]
  rfl

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {c : Cursor sc u} {T : TensorBlocks.Table}
  {b f d W R width header : Nat} {C : Codec F f} {I : InputROM b f}
  {σ : State b f} {A Q : File b} {L : Nat→Nat→Int}

theorem normalizeClass (re : Reach T sc u (after c)) (legal : u.Legal) (weights : W≤(u.n+2)^d)
    (charged : Charged c A Q L R width (WordRenewRoom.cap u W)) (front back : List Code)
    (phys : WordRAM.Native.Probe.index σ header=PortBill.physical u.n) (grand0 : WordRAM.Native.Probe.index σ 16=grand u)
    (space : Small b (2*WordRAM.Native.Low32.Flat.Main.offset d u.n)) (fit : Small b (front.length+21)) :
    ∃ Z J G rank k,Run C I (front++normalizeCode header d++back) (atPC σ Q front.length)
      (.step (atPC σ Z (front.length+22))) k ∧
      k≤58+8*degree d+(billOf (after c) (grand u)+17+GaugeRelocated.total (total (after c)) (grand u)+1) ∧
      GaugeRelocated.Ranks Z.main (total (after c)) rank ∧
      WordRAM.Native.Low32.Flat.Balanced.Protected Q.main G (grand u) (PortBill.physical u.n+1) ∧
      Protected G J ∧ GaugeRelocated.FinalFrame J Z.main ∧ Z.aux=Q.aux ∧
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
  obtain ⟨Z,J,G,rank,k,run,fee,table,low,high,frame,gain,bank,neg,exactPrice⟩:=
    classesNative (C:=C) (I:=I) (σ:=σ) (H:=H) charged main cfg inside pc b0 b1 class'
  exact ⟨Z,J,G,rank,(58+8*degree d)+k,start.append run,by omega,table,low,high,frame,
    gain.trans aux,bank,neg,exactPrice⟩

#print axioms normalizeClass
end WordRAM.FieldCPU.DonorScan
