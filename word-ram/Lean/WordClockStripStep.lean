import WordClockStripPaint
import WordClockStripSkip
namespace WordRAM.FieldCPU.Repair.Reseat.Strip
open Ordinary Native ParityCode ParityMachine Native.Probe WordAudit.Clock
open WordAudit.Clock.Merge (value inside)
open Cycle (loc)
set_option maxHeartbeats 800000
set_option maxRecDepth 2500
variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc p q stop start line alias d h c m g i k j :Nat}
    {C:Codec F f} {I:InputROM b f} {prog pre: List Code} {σ τ υ:State b f} {H:File b} 
    {xs:List Nat} {names labels color J:Nat→Nat}

variable {z:Nat}

structure Wrote (σ τ:State b f) (p q d c j:Nat) :Prop where
  keep:∀i,Small b i→i≠10→i≠11→i≠12→i≠13→i≠19→i≠20→i≠22→
    (i<q ∨ q+3≤i)→index τ i=index σ i
  src:index τ 20=p
  dst:index τ 22=q
  block:index τ q=c
  jump:index τ (q+1)=j
  name:index τ (q+2)=d
  data:τ.data=σ.data
  out:τ.out=σ.out

theorem step (L:Lines b pc (code pc stop) prog) (pos:σ.pc.val=pc)
    (lo:23<p) (la:23<alias) (ld:23<d) (lh:23<h) (lq:23<q)
    (r:index σ 20=p+1) (goOn:index σ 21≤p) (w:index σ 22=q+3)
    (a:index σ p=alias) (b₀:index σ alias=d) (e:index σ d=h) (k₀:index σ h=c) :
    ∃τ y,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) y ∧ y≤24 ∧ τ.pc.val=pc ∧
      Wrote σ τ p q d c
        (if q+3<index σ 23 ∧ index σ (q+3)=c then index σ (q+3+1) else q+3):=by
  obtain ⟨v,u,p₇,K,t10,t12,t13,t20,t22⟩:=fetch (C:=C) (I:=I) (H:=H)
    L pos lo la ld lh r goOn a b₀ e k₀
  have sm:Small b (q+3):=w ▸ inside σ 22
  obtain ⟨s,y,jmp,cost,p14,S,next⟩:=skip (C:=C) (I:=I) (H:=H)
    L p₇ (by omega:23<q+3) (t22.trans w) (t13.trans w) t12
  have same (i:Nat) (low:i≤22) (ne:i≠13):index s i=index v i:=S.regs i (sm.down (by omega)) ne
  have edge:index v 23=index σ 23:=K.regs _ (sm.down (by omega)) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [edge,K.high sm (by omega)] at next
  have eq:index s 13=(if q+3<index σ 23 ∧ index σ (q+3)=c then index σ (q+3+1) else q+3):=by
    rw [next]
    split
    next h=>exact K.high ((inside σ 23).down (by omega)) (by omega)
    rfl
  obtain ⟨τ,write,endPc,T⟩:=paint (C:=C) (I:=I) (H:=H) L p14 lq
    ((same _ (by decide) (by decide)).trans (t22.trans w))
    ((same _ (by decide) (by decide)).trans t10) ((same _ (by decide) (by decide)).trans t12) eq
  refine ⟨τ,_,(u.append jmp).append write,by omega,endPc,⟨?_,?_,T.pos,T.color,T.jump,T.name,
    T.data.trans (S.data.trans K.data),T.out.trans (S.out.trans K.out)⟩⟩
  · intro i h a b c d e f g t
    exact (T.keep _ h e g t).trans ((S.regs _ h d).trans (K.regs _ h a b c d e f g))
  · exact (T.keep _ (sm.down (by omega)) (by decide) (by decide) (.inl (by omega))).trans
      ((same _ (by decide) (by decide)).trans t20)
#print axioms step
end WordRAM.FieldCPU.Repair.Reseat.Strip
