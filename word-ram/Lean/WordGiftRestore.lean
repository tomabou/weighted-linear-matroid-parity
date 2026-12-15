import WordGiftSeek
namespace WordRAM.FieldCPU.Gift.Restore
open Ordinary Native ParityCode Lean.Grind
open Native.Probe (index set set_index set_ok Lines)
open WordBootAuxCPU (atPC inst jumpAt)
open WordBootGate (save captureAt ownEnv sameEnv)
open WordBootWeightInit (litAt)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6400
set_option linter.unusedSectionVars false
variable {F : Type} [Lean.Grind.Field F] [DecidableEq F] {b f n i j k p t : Nat}
  {C : Codec F f} {I : InputROM b f} {σ τ : State b f} {H G L : File b}
  {prog : List Code}

structure Only (σ τ : State b f) : Prop where
  same : ∀i,Small b i→i≠23→index τ i=index σ i
  data : τ.data=σ.data
  out : τ.out=σ.out

theorem Only.trans {υ : State b f} (a : Only σ τ) (d : Only τ υ) : Only σ υ :=
  ⟨fun i si ne=>(d.same i si ne).trans (a.same i si ne),d.data.trans a.data,d.out.trans a.out⟩

theorem seekLoop (site : Lines b p (seek p) prog)
    (room : Small b 23) (fit : Small b n) (read : get H.main .gram 13 0 1=(n:Nat))
    (fixed : Fixed H) (curr : index σ 23=i) (rest : i+k=n) :
    ∃G τ, Run C I prog (atPC σ H (p+4))
      (.step (atPC τ G (p+8))) (18*k+16) ∧ Keeps H G ∧ Only σ τ ∧ index τ 23=n:=by
  induction k generalizing i H σ with
  | zero =>
    obtain ⟨G,a,_,h⟩:=seekStep (C:=C) (I:=I) site read fixed curr (by omega) fit
    rw [ite_eq_left (by omega)] at a
    exact ⟨G,σ,a,h,⟨fun _ _ _=>rfl,rfl,rfl⟩,by omega⟩
  | succ k ih=>
    obtain ⟨G,a,z,h⟩:=seekStep (C:=C) (I:=I) site read fixed curr (by omega) fit
    rw [ite_eq_right (by omega)] at a
    have space : Small b (p+8):=site.cap
    let τ:=Native.Probe.set σ 23 (i+1)
    have hb:=space.down (show p+6≤p+8 by omega)
    have d : Tick C I prog (atPC σ G (p+6)) (.step (atPC τ G (p+7))) 1:=by
      apply inst hb (site.line 6 (by change 6<8;decide)) (R:=.step _) (op:=.inc (.reg 23) (.reg 23))
      change Next.step (si (go σ (p+6)) (.reg 23) (index σ 23+1))=_
      rw [curr]
      simp only [τ,Native.Probe.set,si,next,go,socket,idx_eq hb]
    have e:=jumpAt (C:=C) (I:=I) (σ:=τ) (H:=G) (dest:=p+4)
      (space.down (show p+7≤p+8 by omega)) (site.line 7 (by change 7<8;decide))
    have only : Only σ τ:=⟨fun _ si ne=>set_index si room ne,rfl,rfl⟩
    obtain ⟨B,υ,run,kp,z',last⟩:=ih (i:=i+1) (H:=G) (σ:=τ) (by rw [h.main];exact read)
      z (set_ok (fit.down (by omega))) (by omega)
    rw [show 18*(k+1)+16=16+(1+(1+(18*k+16))) by omega]
    exact ⟨B,υ,a.append (.more d (.more e run)),h.trans kp,only.trans z',last⟩

theorem seekRun (site : Lines b p (seek p) prog)
    (room : Small b 23) (fit : Small b n) (read : get H.main .gram 13 0 1=(n:Nat))
    (pos : σ.pc.val=p) :
    ∃G τ, Run C I prog ⟨σ,H⟩ (.step ⟨τ,G⟩) (18*n+20) ∧ Keeps H G ∧ Only σ τ ∧
      index τ 23=n ∧ τ.pc.val=p+8:=by
  have space : Small b (p+8):=site.cap
  let A:=save H .scale (-1)
  let B:=save A .labels 1
  let D:=save B .tj 13
  have a : Fits b (-1):=room.down (show (-1:Int).natAbs≤23 by decide)
  have d : Fits b 1:=room.down (show (1:Int).natAbs≤23 by decide)
  have e : Fits b 13:=room.down (show (13:Int).natAbs≤23 by decide)
  have t₀:=litAt (C:=C) (I:=I) (σ:=σ) (H:=H) (dst:=.scale)
    (space.down (show p≤p+8 by omega)) (site.line 0 (by change 0<8;decide)) a
  have t₁:=litAt (C:=C) (I:=I) (σ:=σ) (H:=A) (dst:=.labels)
    (space.down (show p+1≤p+8 by omega)) (site.line 1 (by change 1<8;decide)) d
  have t₂:=litAt (C:=C) (I:=I) (σ:=σ) (H:=B) (dst:=.tj)
    (space.down (show p+2≤p+8 by omega)) (site.line 2 (by change 2<8;decide)) e
  have hb:=space.down (show p+3≤p+8 by omega)
  have t₃ : Tick C I prog (atPC σ D (p+3)) (.step (atPC (Native.Probe.set σ 23 0) D (p+4))) 1:=by
    apply inst hb (site.line 3 (by change 3<8;decide)) (R:=.step _) (op:=.lit (.reg 23) 0)
    simp only [dispatch,Native.Probe.set,si,next,go,socket,idx_eq hb]
  have fixed : Fixed D:=⟨ownEnv H .scale a,ownEnv A .labels d,ownEnv B .tj e⟩
  have only : Only σ (Native.Probe.set σ 23 0):=⟨fun _ si ne=>set_index si room ne,rfl,rfl⟩
  obtain ⟨G,τ,r,v,y,e⟩:=seekLoop (C:=C) (I:=I) (σ:=Native.Probe.set σ 23 0) (H:=D)
    site room fit read fixed (set_ok small_zero) (Nat.zero_add n)
  have start : atPC σ H p=⟨σ,H⟩:=by
    rw [←pos]
    simp only [atPC,go,show idx b σ.pc.val=σ.pc from Fin.ext (idx_eq σ.pc.isLt)]
  rw [←start,show 18*n+20=1+(1+(1+(1+(18*n+16)))) by omega]
  exact ⟨G,go τ (p+8),.more t₀ (.more t₁ (.more t₂ (.more t₃ r))),
    Keeps.trans (show Keeps H D from ⟨rfl,rfl,rfl,rfl⟩) v,
    ⟨(only.trans y).same,(only.trans y).data,(only.trans y).out⟩,e,idx_eq space⟩

#print axioms seekRun
end WordRAM.FieldCPU.Gift.Restore
