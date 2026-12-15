import WordClockTemplatePower
import WordClockTemplateHalves
namespace WordAudit.Clock.Template
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}


def pR := copy 6 20 ⋈ₛ add 6 4 ⋈ₛ copy 17 21 ⋈ₛ add 17 4
def offset := copy 7 6 ⋈ₛ dec 7 ⋈ₛ dec 7 ⋈ₛ dec 7 ⋈ₛ dec 7
def add4 := add 7 14 ⋈ₛ add 7 14 ⋈ₛ add 7 14 ⋈ₛ add 7 14
def whereNext:=Plot.test 14 2 (copy 7 20) (offset ⋈ₛ add4)
def link (d p r:Nat):=if d=0 then p else r+4*(d-1)
def derive:=power ⋈ₛ halve ⋈ₛ pR ⋈ₛ whereNext

theorem targets (s:Slots):
    ∃t, Paint pR s t (8*s 4+6) ∧ t 6=s 20+s 4 ∧ t 17=s 21+s 4 ∧
    ∀i,i≠6 → i≠9 → i≠17 → t i=s i:=by
  let a:=write s 6 (s 20)
  have h:Paint (copy 6 20) s a 1:=.act _ _
  obtain ⟨u,r,l,_,m⟩:=addition (i:=6) (j:=4) a (by decide) (by decide) (by decide)
  let v:=write u 17 (u 21)
  have b:Paint (copy 17 21) u v 1:=.act _ _
  obtain ⟨t,z,k,_,f⟩:=addition (i:=17) (j:=4) v (by decide) (by decide) (by decide)
  have a4:a 4=s 4:=rfl
  have v4:v 4=s 4:=m _ (by decide) (by decide)
  have v17:v 17=s 21:=m _ (by decide) (by decide)
  rw [a4] at r
  rw [v4] at z
  refine ⟨t,(h.join (r.join (b.join z))).le (by omega),?_,by rw [k,v17,v4],?_⟩
  · exact (f _ (by decide) (by decide)).trans l
  intro i i6 i9 i17
  rw [f i i17 i9];simp [v,write,i17,m _ i6 i9,a,i6]

theorem four (s:Slots):
    ∃t,Paint add4 s t (16*s 14+8) ∧ t 7=s 7+4*s 14 ∧
    ∀i,i≠7 → i≠9 → t i=s i:=by
  obtain ⟨i₁,g0,a0,_,k0⟩:=addition (i:=7) (j:=14) s (by decide) (by decide) (by decide)
  have e0:i₁ 14=s 14:=k0 _ (by decide) (by decide)
  obtain ⟨i₂,g1,a1,_,k1⟩:=addition (i:=7) (j:=14) i₁ (by decide) (by decide) (by decide)
  have e1:i₂ 14=i₁ 14:=k1 _ (by decide) (by decide)
  obtain ⟨i₃,g2,a2,_,k2⟩:=addition (i:=7) (j:=14) i₂ (by decide) (by decide) (by decide)
  have e2:i₃ 14=i₂ 14:=k2 _ (by decide) (by decide)
  obtain ⟨i₄,g3,a3,_,k3⟩:=addition (i:=7) (j:=14) i₃ (by decide) (by decide) (by decide)
  have e3:i₄ 14=i₃ 14:=k3 _ (by decide) (by decide)
  refine ⟨i₄,(g0.join (g1.join (g2.join g3))).le (by omega),by omega,?_⟩
  intro i i7 i9
  rw [k3 i i7 i9,k2 i i7 i9,k1 i i7 i9,k0 i i7 i9]

theorem forward (s:Slots) (zero:s 2=0) (hi:4≤s 6):
    ∃t,Paint whereNext s t (16*s 14+15) ∧ t 7=link (s 14) (s 20) (s 6) ∧
    ∀i,i≠7 → i≠9 → t i=s i:=by
  by_cases h:s 14=0
  · refine ⟨_,(Paint.branch_yes (i:=14) (j:=2) (d':=offset ⋈ₛ add4)
      (by omega) (Paint.act s (.mov (.reg 7) (.reg 20)))).le (by omega),
      by simp [action,result,Foreign.Weave.target,port,write,link,h],?_⟩
    intro i i7 _; simp [action,Foreign.Weave.target,port,write,i7]
  have pass:∃u,Paint offset s u 5 ∧ u 7=s 6-4 ∧ ∀i,i≠7→u i=s i:=by
    refine ⟨_,⟨_,Draw.join (Draw.op _ (.mov (.reg 7) (.reg 6))) (Draw.join (Draw.op _ (.dec 7)) (Draw.join (Draw.op _ (.dec 7)) (Draw.join (Draw.op _ (.dec 7)) (Draw.op _ (.dec 7))))),by decide⟩,?_,?_⟩
    · simp [action,result,Foreign.Weave.target,port,write];omega
    intro i i7;simp [action,Foreign.Weave.target,port,write,i7]
  obtain ⟨u,g,m,l⟩:=pass
  obtain ⟨t,r,v,w⟩:=four u
  have:=l 14 (by decide)
  refine ⟨t,(Paint.branch_no (i:=14) (j:=2) (c':=copy 7 20) (by omega) (g.join r)).le
    (by omega),by rw [link,ite_eq_right h];omega,fun i a b=>(w i a b).trans (l i a)⟩

structure Addresses (s t:Slots) : Prop where
  right:t 6=s 20+9*2^(s 14)
  extra:t 17=s 21+9*2^(s 14)
  go:t 7=link (s 14) (s 20) (s 20+9*2^(s 14))
  left:t 10=s 15/2
  rest:t 11=s 15-s 15/2
  keep:∀i,(i<4 ∨ i=5 ∨ (12≤i ∧ i≤16) ∨ 19≤i)→t i=s i

theorem computed (s:Slots) (zero:s 2=0):
    ∃t,Paint derive s t (108*2^(s 14)+22*s 14+8*s 15+37) ∧ Addresses s t:=by
  obtain ⟨a,g,v,m⟩:=scale s
  obtain ⟨b,p,l,r,n⟩:=halves a
  obtain ⟨c,t,e,h,z⟩:=targets b
  have keep (i:Nat) (hi:i=2 ∨ 12≤i ∧ i≤16 ∨ 19≤i):c i=s i:=by
    rw [z _ (by omega) (by omega) (by omega),n _ (by omega) (by omega) (by omega),
        m _ (by omega) (by omega) (by omega) (by omega)]
  have b4:b 4=9*2^(s 14):=(n _ (by decide) (by decide) (by decide)).trans v
  have s14:=keep 14 (by decide)
  have s20:=keep 20 (by decide)
  have s21:=keep 21 (by decide)
  have a15:a 15=s 15:=m _ (by decide) (by decide) (by decide) (by decide)
  have pos:=Nat.two_pow_pos (s 14)
  obtain ⟨u,g₁,q,k⟩:=forward c ((keep _ (by decide)).trans zero) (by omega)
  have b20:b 20=s 20:=(z _ (by decide) (by decide) (by decide)).symm.trans s20
  have b21:b 21=s 21:=(z _ (by decide) (by decide) (by decide)).symm.trans s21
  refine ⟨u,(g.join (p.join (t.join g₁))).le (by omega),?_,?_,?_,?_,?_,?_⟩
  · rw [k _ (by decide) (by decide),e,b20,b4]
  · rw [k _ (by decide) (by decide),h,b21,b4]
  · rw [q,s14,s20,e,b20,b4]
  · rw [k _ (by decide) (by decide),z _ (by decide) (by decide) (by decide),l,a15]
  · rw [k _ (by decide) (by decide),z _ (by decide) (by decide) (by decide),r,a15]
  intro i f
  rw [k _ (by omega) (by omega),z _ (by omega) (by omega) (by omega),
      n _ (by omega) (by omega) (by omega),m _ (by omega) (by omega) (by omega) (by omega)]

#print axioms computed
end WordAudit.Clock.Template
