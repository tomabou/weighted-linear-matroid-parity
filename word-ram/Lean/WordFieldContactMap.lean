import WordFieldContactCanonical
import WordGaugeDeckCtrl

/-! Materialize the actual Canon map into one shared ordinary index
array, then point both row and column maps at it. The two scratch
register stores do not change the matrix, directory or result. -/
namespace WordRAM.FieldCPU.ContactSeed
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open PortGauge
open PortChart (tape)
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.FieldCPU.DonorScan.Deck (read)
open WordRAM.FieldCPU.DonorScan.Deck.Bits (loader loaderLength Source transfer)
open WordBootAuxCPU (atPC)
open WordBootCursor (write write_other write_read)
open WordBootScanInit (movAt)
open PortClip (Live)
open PortBill (physical)
open StencilPort (header)
open StencilStartup (directory)
set_option maxRecDepth 9200
set_option maxHeartbeats 720000
set_option linter.unusedSectionVars false

def mapCode (pc : Nat) : List Code := loader slotExpr pc++
  [Code.ordinary (.mov (.reg 24) (.reg 27)),Code.ordinary (.mov (.reg 25) (.reg 27))]

theorem mapLen (pc : Nat) : (mapCode pc).length=16 := rfl

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P] [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P] {u : Input F P}
  {s : ForestLine.Executable.Frontline F P} {S : FiveStore.Store F} {X : Ctrl F P}
  {names : Nat→Nat} {b f n p pc : Nat} {H : File b} {C : Codec F f}
  {prog : List Code} {t : TensorBlocks.Table}

theorem mapNative (I : InputROM b f) (site : DonorScan.Deck.Site prog b pc (mapCode pc))
    (src : Source (WordBootGate.save H .hit 0) slotExpr (physical u.n) (200+13*physical u.n)
      (axisMap s (physical u.n) names))
    (base : read (lower b C X) 27=p) (zero : read (lower b C X) 29=0)
    (dest : read (lower b C X) 30=p) (count : read (lower b C X) 36=physical u.n)
    (lo : directory t u.n+9*physical u.n≤p) (high : p+physical u.n≤X.index (header t+1))
    (live : Live t u S X) (pre : Start prog u (jump X pc) n) (highPC : pc+16≤n) (fit : Small b n)
    (layout : Small b 66) :
    ∃ Y B k,Run C I prog (state C H (jump X pc)) (.step (state C B (jump Y (pc+16)))) k ∧
      k≤7+(217+13*physical u.n)*physical u.n ∧
      Reroll.Maps Y (physical u.n) (axisMap s (physical u.n) names) (axisMap s (physical u.n) names) ∧
      Live t u S Y ∧ Start prog u (jump Y (pc+16)) (n+k) ∧
      DonorScan.Deck.Bits.Stable H B ∧ Y.result=X.result ∧ Y.value=X.value ∧
      Y.index (header t+1)=X.index (header t+1) ∧
      (∀i,36<i→i<p∨p+physical u.n≤i→Y.index i=X.index i) := by
  let σ:=lower b C X
  let N:=physical u.n
  have pos : 49≤p := by
    have f:=PortGauge.Deck.floor t u.n
    unfold PortGauge.Deck.key at f
    omega
  have ptr : Small b (p+N) := fit.down (Nat.le_trans high (pre.moves.2 _))
  have w24 : Small b 24 := layout.down (by decide)
  have w25 : Small b 25 := layout.down (by decide)
  obtain ⟨τ,B,k,run,cur,filled,pad,stable,fee⟩:=transfer (C:=C) (I:=I) site.left src
    base zero dest count (by omega) ptr
  have a := movAt (C:=C) (I:=I) (σ:=τ) (H:=B) (r:=24) (a:=27)
    (site.cap.down (show pc+14≤pc+(mapCode pc).length by rw [mapLen];omega))
    (site.right.line 0 (by decide)) cur.base
  have q : read (write τ 24 p) 27=p :=
    (write_other _ _ w24 (layout.down (by decide)) (by decide)).trans cur.base
  have z := movAt (C:=C) (I:=I) (σ:=write τ 24 p) (H:=B) (r:=25) (a:=27)
    (site.cap.down (show pc+15≤pc+(mapCode pc).length by rw [mapLen];omega))
    (site.right.line 1 (by decide)) q
  let τ' := write (write τ 24 p) 25 p
  have steps : Run C I prog (atPC σ H pc) (.step (atPC τ' B (pc+16))) (k+2) :=
    run.append (.more a (.one z))
  have keep (i : Nat) (small : Small b i) (scope : i<24∨36<i) (off : i<p∨p+N≤i) :
      read τ' i=read σ i :=
    (write_other _ _ w25 small (by omega)).trans
      ((write_other _ _ w24 small (by omega)).trans (pad.other _ small (by omega) off))
  have change0 : Alumni.Changes σ τ' p N:=⟨keep,pad.data,pad.out⟩
  obtain ⟨trace,start⟩:=Alumni.reloadRun pre highPC steps change0
  let Y:=Alumni.reload X τ'
  have row : Y.index 24=p := (Alumni.reload_eq _ _ w24).trans
    ((write_other _ _ w25 w24 (by decide)).trans (write_read _ _ (ptr.down (Nat.le_add_right ..))))
  have col : Y.index 25=p := (Alumni.reload_eq _ _ w25).trans
    (write_read _ _ (ptr.down (Nat.le_add_right ..)))
  have entry (i : Nat) (hi:i<N) : Y.index (p+i)=axisMap s N names i := by
    have si := ptr.down (show p+i≤p+N by omega)
    have h0 : 0<[axisMap s (physical u.n) names (0+i)].length := by simp
    have h:read τ (p+i)=axisMap s N names i := by simpa [Low32.Flat.atAxis] using ((filled i hi) 0 h0)
    rw [Alumni.reload_eq _ _ si,show read τ' (p+i)=read τ (p+i) from
      (write_other _ _ w25 si (by omega)).trans (write_other _ _ w24 si (by omega))]
    exact h
  have pinned (i : Nat) (pin : Arena.pinned t (physical u.n) (directory t u.n) (tape X) i) : Y.index i=X.index i := by
    change i<7 ∨ i=9 ∨ (header t≤i ∧ i<directory t u.n+physical u.n*9) ∨ X.index (header t+1)≤i at pin
    have q:36<header t:=by unfold header RollRowRoute.fence RollRowRoute.bank;omega
    change Y.index i=X.index i
    by_cases si : Small b i
    · rw [Alumni.reload_eq _ _ si,keep _ si (by omega) (by omega)]
      exact DonorScan.stateIndex C si (fit.down (pre.moves.2 i))
    exact ite_eq_right si
  have valid : Live t u S Y := Arena.preserve (Y:=tape Y) live pinned rfl
  have same : Y.index (header t+1)=X.index (header t+1) := by
    apply pinned
    unfold Arena.pinned directory physical
    omega
  have fee' : k≤5+(217+13*physical u.n)*physical u.n := by rwa [←Nat.add_assoc] at fee
  have far (i:Nat) (hi:36<i) (off:i<p∨p+physical u.n≤i) : Y.index i=X.index i := by
    by_cases si : Small b i
    · rw [Alumni.reload_eq _ _ si,keep _ si (.inr hi) off]
      exact DonorScan.stateIndex C si (fit.down (pre.moves.2 i))
    exact ite_eq_right si
  exact ⟨Y,B,k+2,trace,by omega,⟨by rw [row];exact pos,by rw [col];exact pos,
    fun i hi=>by rw [row];exact entry _ hi,fun i hi=>by rw [col];exact entry _ hi⟩,
    valid,start,stable,rfl,rfl,same,far⟩

#print axioms mapNative
end WordRAM.FieldCPU.ContactSeed
