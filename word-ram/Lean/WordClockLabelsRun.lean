import WordClockLabelsLink
namespace WordRAM.FieldCPU.Repair.Reseat.LabelMap
open Ordinary Native Probe WordAudit.Foreign.Weave ParityCode
set_option maxHeartbeats 900000
set_option maxRecDepth 3000
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc p q stop start line alias d h c m g i k j n z :Nat}
    {C:Codec F f} {I:InputROM b f} {prog pre: List Code} {σ τ υ:State b f} {H:File b}
    {s t y:Slots}

open Strip (Data)
open WordAudit.Clock.Cycle (loc)
variable {xs:List Nat} {names labels heads color J:Nat→Nat} {H₀:File b}


variable {p₁ p₂:Nat}

theorem run (a:Setup σ p n q d start line xs names labels heads color)
    (L:Layout b pc p₁ p₂ prog) (pos:σ.pc.val=pc)
    (low:Arena.Low σ z) (lit:Address.static (erase prog)≤z)
    (room:Small b (z+fee n xs.length)):
    ∃υ k J,Run C I prog ⟨σ,H⟩ (.step ⟨υ,H⟩) k ∧ k≤fee n xs.length ∧
      υ.pc.val=p₂+width restore ∧ Preserved σ υ q n line xs.length ∧
      WordAudit.Clock.Cycle.Array υ line xs color J names ∧ WordClockJump.Good xs color J ∧
      Arena.Low υ (z+k):=by
  have l:=a.low;have e:=a.sep;have h:=a.room;have cap:=a.cap
  have eq:p+n≤q:=Nat.le_trans e (Nat.le_trans (Nat.le_add_right _ _) h)
  have src:Capped (index σ) z:=fun i=>low (idx b i)
  obtain ⟨v,c,save,j,atV,sh⟩:=publish (C:=C) (I:=I) (H:=H) L.src pos src
    (room.down (by unfold fee;omega)) l eq cap a.r24 a.r25 a.r26 a.r13
  have saved (i:Nat) (lo:20≤i) (hi:i≤26):index v i=index σ i:=
    sh.frame _ (cap.down (by omega)) (by unfold fixed;omega) (.inl (by omega)) (.inl (by omega))
  have next:Small b p₂:=L.endAt.cap.down (Nat.le_add_right _ _)
  obtain ⟨τ,t,J,burst,endPc,steps,stable,arr,good⟩:=Strip.build (C:=C) (I:=I) (H:=H)
    L.loop next (atV.trans L.first.symm) (a.data sh) (by omega)
    ((saved _ (by decide) (by decide)).trans a.r20) ((saved _ (by decide) (by decide)).trans a.r21)
    ((saved _ (by decide) (by decide)).trans a.r22) ((saved _ (by decide) (by decide)).trans a.r23)
  have full:=save.append burst
  have small:Arena.Low τ (z+(c+t)):=Arena.bound low lit full
  have same (i:Nat) (lo:24≤i) (hi:i≤26):index τ i=index σ i:=
    (stable.1 i (cap.down (by omega)) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (.inl (by omega))).trans
    (saved _ (by omega) hi)
  have archive (i:Nat) (m:i<n):index τ (q+i)=index σ (p+i):=
    (stable.1 _ (cap.down (by omega)) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (.inr (by omega))).trans (sh.stored i m)
  obtain ⟨υ,k,r,fee',finish,keep',data,out⟩:=retire (C:=C) (I:=I) (H:=H) L.endAt endPc
    (z:=z+(c+t)) (fun i=>small (idx b i)) (room.down (by unfold fee;omega)) l eq cap
    ((same _ (by decide) (by decide)).trans a.r24) ((same _ (by decide) (by decide)).trans a.r25)
    ((same _ (by decide) (by decide)).trans a.r26) archive
  refine ⟨υ,_,J,full.append r,by unfold fee;omega,finish,⟨?_,data.trans (stable.2.1.trans sh.data),
    out.trans (stable.2.2.trans sh.out)⟩,copyArray a arr keep',good,Arena.bound low lit (full.append r)⟩
  intro i sm reg gap safe
  unfold keep at reg
  have fixedAt:fixed i:=by unfold fixed;omega
  rw [keep' _ sm fixedAt]
  split
  · rfl
  exact (stable.1 _ sm (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) gap).trans (sh.frame _ sm fixedAt (by omega) safe)

#print axioms run
end WordRAM.FieldCPU.Repair.Reseat.LabelMap
