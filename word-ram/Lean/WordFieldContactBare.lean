import WordFieldContactMaskTape
import WordFieldContactRegion
import WordGaugeDeckCtrl

namespace WordRAM.FieldCPU.ContactSeed.CardWords
open Lean.Grind WordRAM Ordinary Native ParityCode ParityRectRun
open WordRAM.Native.Low32.Chrono.Tint
open WordRAM.FieldCPU.DonorScan.Deck (read Site)
open WordRAM.FieldCPU.DonorScan.Deck.Bits (loader Source transfer Stable)
open WordBootGate (save)
open WordBootAuxCPU (atPC)
open WordRAM.FieldCPU.ContactSeed.CopyMap (cutMask)
open PortChart (tape)
open PortBill (physical)
open ParityPeelPass (Gate)
set_option maxHeartbeats 1300000
set_option maxRecDepth 9500
set_option linter.unusedSectionVars false

variable {F P : Type} [Lean.Grind.Field F] [DecidableEq F] [IntModule P] [LE P] [DecidableLE P]
  [DecidableEq P] [LT P] [Std.IsLinearOrder P] [Std.LawfulOrderLT P] [OrderedAdd P]
  {u : Input F P} {X : Ctrl F P} {b f pc n p base : Nat} {H : File b} {C : Codec F f}
  {prog : List Code} {g : Gate Nat}

theorem maskNative (I : InputROM b f) (e : Expr) (limit : Nat) (loc : DonorScan.Deck.Site prog b pc (loader e pc))
    (src : Source (save H .hit 0) e (physical u.n) limit (fun j=>(PortTwin.inside g j).toNat))
    (addr : read (lower b C X) 27=base) (z : read (lower b C X) 29=0)
    (ptr : read (lower b C X) 30=p) (dim : read (lower b C X) 36=physical u.n)
    (low : 37≤p) (sp : Small b (p+physical u.n))
    (start : Start prog u (jump X pc) n) (large : pc+14≤n) (fit : Small b n) :
    ∃Y B steps,Run C I prog (state C H (jump X pc)) (.step (state C B (jump Y (pc+14)))) steps ∧
      steps≤5+(17+limit)*physical u.n ∧ Start prog u (jump Y (pc+14)) (n+steps) ∧
      (∀i<physical u.n,Y.index (p+i)=(PortTwin.inside g i).toNat) ∧
      (∀i,(i<30∨32<i)→(i<p∨p+physical u.n≤i)→Y.index i=X.index i) ∧
      Y.index 30=p+physical u.n ∧
      Y.field=X.field ∧ Y.value=X.value ∧ Y.result=X.result ∧ Stable H B := by
  obtain ⟨τ,B,j,run,done,filled,pad,st,fee⟩:=transfer (C:=C) (I:=I) loc src addr z ptr dim low sp
  have keep (i : Nat) (s : Small b i) (off : i<30∨32<i) (no : i<p∨p+physical u.n≤i) :
      read τ i=read (lower b C X) i := pad.other _ s (by omega) no
  obtain ⟨trace,advance⟩:=Alumni.reloadRun start large run ⟨fun i si r away=>keep i si (by omega) away,pad.data,pad.out⟩
  let Y:=Alumni.reload X τ
  refine ⟨Y,B,j,trace,fee,advance,?_,?_,?_,rfl,rfl,rfl,st⟩
  · intro i hi
    rw [Alumni.reload_eq _ _ (sp.down (show p+i≤p+physical u.n by omega))]
    have h0 : 0<[(PortTwin.inside g (0+i)).toNat].length := by simp
    simpa [Low32.Flat.atAxis] using ((filled i hi) 0 h0)
  · intro i reg away
    by_cases si : Small b i
    · rw [Alumni.reload_eq _ _ si,keep _ si reg away]
      exact DonorScan.stateIndex C si (fit.down (start.moves.2 i))
    exact ite_eq_right si
  exact (Alumni.reload_eq _ _ (sp.down (show 30≤p+physical u.n by omega))).trans done.ptr

theorem buildBare {N M J E A : Nat} {Y : Ctrl F P} (old : M+N≤J) (head : J+7≤E)
    (ends : E<p ∧ p+N≤A)
    (tip : Y.index J=PortTwin.tip g) (bud : Y.index (J+1)=PortTwin.bud g)
    (mode : Y.index (J+2)=(!g.tipRow).toNat) (mask : Y.index (J+3)=p)
    (bits : ∀i<N,Y.index (p+i)=(PortTwin.inside g i).toNat) (range : g.col<N ∧ g.row<N) :
    PortTwin.Seed.Bare N M A E Y g J := by
  have sm:E<A := by omega
  refine ⟨old,head,sm,tip,bud,mode,by rw [mask];exact ends.1,by rw [mask];exact ends.2,?_,range.1,range.2⟩
  intro i hi
  rw [mask]
  exact bits _ hi

theorem fromBareOld {N M J E A : Nat} {Y : Ctrl F P}
    (card : PortTwin.Seed.Bare N M A E Y g J) (pad : Y.index (J+6)=M) :
    PortGauge.Polish.Card N M A Y g J := by
  have more := card.room
  have low := card.low
  have high := card.high
  have first := card.first
  exact ⟨low,by omega,card.tip,card.bud,card.mode,by omega,card.last,card.source,pad,card.toCol,card.toRow⟩

#print axioms maskNative
#print axioms buildBare
end WordRAM.FieldCPU.ContactSeed.CardWords
