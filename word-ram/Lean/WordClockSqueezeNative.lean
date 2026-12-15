import WordClockSqueeze
import WordAuditPaper
import WordAuditStroke

namespace WordAudit.Clock.Squeeze
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 600000
set_option maxRecDepth 2400
variable {s u:Slots} {i j q p k:Nat} {xs:List Nat} {name:Nat→Nat}


theorem machine_run (low:10<s 13) (hi:s 13+xs.length=s 14)
    (r:row s (s 13) name xs):
    ∃t,Paint machine s t (11*xs.length+5) ∧ t 6=s 14 ∧
      t 8=s 13+(trim name 0 xs).length ∧ row t (s 13) name (trim name 0 xs) ∧
      ∀i,safe i→(i<s 13 ∨ s 14≤i)→t i=s i:=by
  let a:=write s 6 (s 13)
  let b:=write a 7 (a 14)
  let c:=write b 8 (b 13)
  let d:=write c 9 0
  have p1:Paint (copy 6 13) s a 1:=.act _ _
  have p2:Paint (copy 7 14) a b 1:=.act _ _
  have p3:Paint (copy 8 13) b c 1:=.act _ _
  have p4:Paint (clear 9) c d 1:=.act _ _
  have regs:d 6=s 13 ∧ d 7=s 14 ∧ d 8=s 13 ∧ d 9=0:=by simp [d,c,b,a,write]
  have stable(i:Nat)(ok:safe i):d i=s i:=by
    unfold safe at ok
    simp [d,c,b,a,write,show i≠6 by omega,show i≠7 by omega,show i≠8 by omega,show i≠9 by omega]
  have tail:row d (d 6) name xs:=by
    intro i j h;rw [regs.1,stable _ (.inr (by omega))];exact r i j h
  obtain ⟨t,step,v,w,o,keep⟩:=sweep xs (by omega) (by omega) (by omega) tail
  rw [regs.2.2.2,regs.2.2.1] at w o
  refine ⟨t,(p1.join (p2.join (p3.join (p4.join step)))).le (by omega),v.trans regs.2.1,w,o,?_⟩
  intro i ok off
  exact (keep _ ok (by omega)).trans (stable _ ok)

variable {F:Type} [Lean.Grind.Field F] [DecidableEq F] {b f pc n:Nat}
    {C:Codec F f} {I:InputROM b f} {prog:List Code} {σ:State b f} {H:File b}

theorem run (L:Lines b pc (emit machine pc) prog) (start:σ.pc.val=pc)
    (low:10<q) (first:index σ 13=q) (last:index σ 14=q+xs.length)
    (loaded:Merge.Loaded σ q name xs)
    (size:Capped (index σ) n) (sm:Small b (n+(11*xs.length+5))) :
    ∃τ fee,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) fee ∧ fee≤11*xs.length+5 ∧
      τ.pc.val=pc+width machine ∧ index τ 8=q+(trim name 0 xs).length ∧
      Merge.Loaded τ q name (trim name 0 xs) ∧
      (∀i,Small b i→safe i→(i<q∨q+xs.length≤i)→index τ i=index σ i) ∧
      τ.data=σ.data ∧ τ.out=σ.out:=by
  have cover:Small b (q+xs.length):=last ▸ Merge.inside σ 14
  have at8:Small b 8:=cover.down (by omega)
  have domain:row (index σ) (index σ 13) name xs:=by rw [first];exact loaded
  obtain ⟨t,draw,_,endAt,out,keep⟩:=machine_run (by omega) (by omega) domain
  have high:Small b (peak machine):=sm.down (by
    have a:peak machine=14:=by decide
    have z:=size 14;omega)
  obtain ⟨τ,fee,ev,pay,pc',ix,data,res⟩:=realize (C:=C) (I:=I) (H:=H) draw L high start size sm
  rw [first] at endAt out keep
  refine ⟨τ,fee,ev,pay,pc',(ix 8 at8).trans endAt,?_,?_,data,res⟩
  · intro i j e
    have di:i<(trim name 0 xs).length:=(List.getElem?_eq_some_iff.mp e).choose
    have:= (trim_sub name 0 xs).length_le
    exact (ix _ (cover.down (by omega))).trans (out i j e)
  intro i si good off
  exact (ix _ si).trans (keep _ good (by omega))

#print axioms run
end WordAudit.Clock.Squeeze
