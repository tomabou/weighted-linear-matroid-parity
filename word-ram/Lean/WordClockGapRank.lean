import WordClockGapProbe
import WordAuditPaper
import WordAuditStroke
namespace WordAudit.Clock.Agenda.Gap.Rank
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}


def getKey:=read 25 22 ⋈ₛ inc 25 ⋈ₛ inc 25 ⋈ₛ read 25 25 ⋈ₛ
   Plot.op (.mov (.ptr 24) (.ptr 25)) ⋈ₛ inc 22 ⋈ₛ inc 24
def script:=Plot.loop 22 23 getKey
def loadAt (s:Slots) (a:Nat):=s (s (s a+2))
def clearReg (j:Nat):Prop:=j≠22 ∧ j≠24 ∧ j≠25
def entries (s:Slots) (p q e:Nat):Prop:=
  ∀i<e,31<p+i ∧ p+i<q ∧ 31<s (p+i)+2 ∧ s (p+i)+2<q ∧
      31<s (s (p+i)+2) ∧ s (s (p+i)+2)<q
set_option linter.unusedSimpArgs false

theorem unit (s:Slots) (hi:31<s 24) (l:31<s (s 22)+2) (h:31<s (s (s 22)+2)):
    ∃t,Draw getKey s t 7 ∧ t 22=s 22+1 ∧ t 24=s 24+1 ∧ t (s 24)=loadAt s (s 22)
      ∧ ∀i,clearReg i→i≠s 24→t i=s i:=by
  refine ⟨_,Draw.join (Draw.op _ (.mov (.reg 25) (.ptr 22))) (Draw.join (Draw.op _ (.inc 25)) (Draw.join (Draw.op _ (.inc 25)) (Draw.join (Draw.op _ (.mov (.reg 25) (.ptr 25))) (Draw.join (Draw.op _ (.mov (.ptr 24) (.ptr 25))) (Draw.join (Draw.op _ (.inc 22)) (Draw.op _ (.inc 24))))))),?_,?_,?_,?_⟩
  all_goals simp [loadAt,action,result,Foreign.Weave.target,port,write,Nat.add_assoc,
    show s 24≠22 by omega,show s 24≠24 by omega,show s 24≠25 by omega,
    show 22≠s 24 by omega,show 24≠s 24 by omega,
    show s (s 22)+2≠25 by omega,show s (s (s 22)+2)≠25 by omega]
  intro i x y; simp [x.1,x.2.1,x.2.2,y]

variable {p q:Nat}
theorem copyAll (s:Slots) (e:Nat) (hi:31<q) (p₀:s 22=p) (q₀:s 24=q)
    (p₁:s 23=p+e) (ok:entries s p q e):
    ∃t,Paint script s t (9*e+1) ∧ (∀i<e,t (q+i)=loadAt s (p+i))
      ∧ ∀i,clearReg i→(i<q ∨ q+e≤i)→t i=s i:=by
  induction e generalizing s p q with
  | zero=>exact ⟨s,⟨_,.done (by omega),by omega⟩,by simp,fun _ _ _=>rfl⟩
  | succ e ih=>
    obtain ⟨a,b,c,d,f,g⟩:=ok 0 (by omega)
    simp only [Nat.add_zero] at a b c d f g
    obtain ⟨v,draw,left,right,k,off⟩:=unit s (by omega) (by rw [p₀];exact c) (by rw [p₀];exact f)
    rw [p₀,q₀] at k
    rw [q₀] at off
    have keep (j:Nat) (lo:31<j) (up:j<q):v j=s j:=off j (by unfold clearReg;omega) (by omega)
    have facts (i:Nat) (lt:i<e):
        loadAt v (p+1+i)=loadAt s (p+(i+1)) ∧
        31<p+1+i ∧ p+1+i<q+1 ∧ 31<v (p+1+i)+2 ∧ v (p+1+i)+2<q+1 ∧
        31<v (v (p+1+i)+2) ∧ v (v (p+1+i)+2)<q+1:=by
      obtain ⟨l₀,h₀,l₁,h₁,l₂,h₂⟩:=ok (i+1) (by omega)
      unfold loadAt
      rw [show p+1+i=p+(i+1) by omega,keep _ l₀ h₀,keep _ l₁ h₁,keep _ l₂ h₂]
      exact ⟨rfl,l₀,by omega,l₁,by omega,l₂,by omega⟩
    obtain ⟨t,run,vals,rest⟩:=ih v (p:=p+1) (q:=q+1) (by omega) (by omega) (by omega)
      (by rw [off _ (by unfold clearReg;decide) (by omega)];omega)
      (fun i m=>(facts i m).2)
    refine ⟨t,(Paint.more (i:=22) (j:=23) (by omega) (show Paint getKey s v 7 from ⟨_,draw,by omega⟩)
      run).le (by omega),?_,?_⟩
    · intro i le
      cases i with
      | zero=>simpa using (rest q (by unfold clearReg;omega) (by omega)).trans k
      | succ i=>
        rw [show q+(i+1)=q+1+i by omega,vals i (by omega)]
        exact (facts i (by omega)).1
    intro j hj outside
    rw [rest _ hj (by omega),off _ hj (by omega)]

theorem issue (L:Lines b pc (emit script pc) prog) (here:σ.pc.val=pc)
    (hi:31<q) (p₀:index σ 22=p) (q₀:index σ 24=q)
    (p₁:index σ 23=p+k) (ok:entries (index σ) p q k)
    (low:Capped (index σ) n) (room:Small b (n+(9*k+1))) (cap:Small b (q+k)):
    ∃τ c,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) c ∧ c≤9*k+1 ∧ τ.pc.val=pc+9 ∧
      (∀i<k,index τ (q+i)=loadAt (index σ) (p+i)) ∧
      (∀i,Small b i→clearReg i→(i<q ∨ q+k≤i)→index τ i=index σ i) ∧
      τ.data=σ.data ∧ τ.out=σ.out:=by
  obtain ⟨y,u,vals,rest⟩:=copyAll _ _ hi p₀ q₀ p₁ ok
  obtain ⟨τ,c,ev,z,atPc,eq,data,out⟩:=realize (C:=C) (I:=I) (H:=H) u L
    (cap.down (Nat.le_trans (show peak script≤31 by decide) (by omega))) here low room
  exact ⟨τ,c,ev,z,atPc,fun i m=>(eq _ (cap.down (by omega))).trans (vals i m),
    fun i si x y=>(eq _ si).trans (rest i x y),data,out⟩
#print axioms issue
end WordAudit.Clock.Agenda.Gap.Rank
