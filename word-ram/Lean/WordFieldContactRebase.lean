import WordFieldContactMap

namespace WordRAM.FieldCPU.ContactSeed
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortGauge
open WordRAM.Native.Low32 (Const)
open WordRAM.Native.Low32.Chrono (Present)
open WordRAM.Native.Low32.Chrono.Decode (Data)
open WordRAM.FieldCPU.DonorScan.Deck (read)
open StencilPort (header)
open StencilStartup (directory)
open PortBill (physical)
open PortClip (Live)
open ChartNative (code)
set_option maxRecDepth 9000
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false

def afterMap (front : List Code) := front++mapCode front.length

def canonImage (t : TensorBlocks.Table) (front back : List Code) (ret : Nat) :=
  ChartNative.code (Reroll.cmd t) (afterMap front) ret back

theorem mapPrefix {b : Nat} (t : TensorBlocks.Table) (front back : List Code) (ret : Nat)
    (fit : Small b (front.length+16)) :
    DonorScan.Deck.Site (canonImage t front back ret) b front.length (mapCode front.length) := by
  refine ⟨by rwa [mapLen],?_⟩
  unfold canonImage ChartNative.code afterMap
  simpa only [List.append_assoc] using
    (WordBootCell.embedded front (mapCode front.length) (ChartNative.body (Reroll.cmd t) (front++mapCode front.length).length++Code.ordinary (.jump ret)::back))

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {sc : Scalars P} {s : ForestLine.Executable.Frontline F P}
  {S : FiveStore.Store F} {X : Ctrl F P} {g : Nat→Nat} {b f n p ret top : Nat} {H : File b}

def mapFee (N : Nat) := 7+(217+13*N)*N

theorem rebase (sc : Scalars P) (t : TensorBlocks.Table) (C : Codec F f) (weights : Ix b→Word b) (front back : List Code)
    (live : Live t u S X) (model : WordField.Model s g top S) (boxed : s.desk.shelf.Box)
    (names : ∀i∈s.desk.shelf.axes,Data H.main s g i) (active : activeSlots H.main (physical u.n) s)
    (cfg : Const H.env) (dim : atReg H.env .terms (physical u.n)) (size : top≤physical u.n)
    (base : read (lower b C X) 27=p) (zero : read (lower b C X) 29=0)
    (dest : read (lower b C X) 30=p) (count : read (lower b C X) 36=physical u.n)
    (lo : directory t u.n+9*physical u.n≤p) (high : p+physical u.n≤X.index (header t+1))
    (pre : Start (canonImage t front back ret) u (jump X front.length) n) (pcHi : front.length+16≤n) (retOk : ret≤n)
    (fit : Small b n) (room : Small b (n+mapFee (physical u.n)+Reroll.cost t u.n)) :
    ∃ Y B k,Run C ⟨image b C u,weights⟩ (canonImage t front back ret)
        (state C H (jump X front.length)) (.step (state C B (jump Y ret))) k ∧
      k≤mapFee (physical u.n)+Reroll.cost t u.n+1 ∧
      Live t u (FiveStore.initial s.desk.shelf.M) Y ∧
      X.index (header t+1)+physical u.n*physical u.n≤Y.index (header t+1) ∧
      DonorScan.Deck.Bits.Stable H B ∧ Y.result=X.result ∧ Y.value=X.value ∧
      (∀ i,PortGauge.Deck.key t u.n≤i→i<X.index (header t+1)→i<p∨p+physical u.n≤i→Y.index i=X.index i) ∧
      Start (canonImage t front back ret) u (jump Y ret) (n+mapFee (physical u.n)+Reroll.cost t u.n) := by
  let I : InputROM b f:=⟨image b C u,weights⟩
  have cfg' : Const (WordBootGate.save H .hit 0).env := ⟨cfg.one,cfg.neg,cfg.space⟩
  have src := slotSource cfg' (show atReg (WordBootGate.save H .hit 0).env .terms (physical u.n) from dim)
    active names model.toIndexed size
  obtain ⟨Z,B,k,loaded,fee,loads,alive,pre',env,res,val,same,far⟩:=mapNative I
    (mapPrefix t front back ret (fit.down pcHi)) src base zero dest count lo high live pre pcHi fit cfg.space
  have pos : (afterMap front).length=front.length+16 := by rw [afterMap,List.length_append,mapLen]
  rw [←pos] at loaded pre'
  have fee' : k≤mapFee (physical u.n) := fee
  have cap := room.down (show n+k+Reroll.cost t u.n≤_ by omega)
  obtain ⟨Y,j,native,fee'',rebuilt,endAt⟩:=canonicalNative sc t C weights (afterMap front) back alive model size
    boxed loads pre' (Nat.le_trans retOk (Nat.le_add_right ..)) cap
  refine ⟨Y,B,k+j,loaded.append native,by omega,rebuilt.live,by rw [←same];exact rebuilt.grown,
    env,rebuilt.result.trans res,rebuilt.value.trans val,?_,?_⟩
  · intro i lo hi off
    have a:=PortGauge.Deck.floor t u.n
    have h:=rebuilt.grown
    rw [same] at h
    exact (rebuilt.keep _ lo (by omega)).trans (far _ (by omega) off)
  have grow (v : Nat) (hi : v≤n+k+Reroll.cost t u.n) :
      v≤n+mapFee (physical u.n)+Reroll.cost t u.n := by omega
  exact ⟨⟨grow _ endAt.moves.1,fun i=>grow _ (endAt.moves.2 i)⟩,grow _ endAt.prog,
    grow _ endAt.rows,grow _ endAt.pairs,grow _ endAt.columns⟩

#print axioms rebase
end WordRAM.FieldCPU.ContactSeed
