import WordClockShift
import WordAuditStroke
namespace WordAudit.Clock.Agenda
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 820000
set_option maxRecDepth 4200
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}


namespace Selector
def remain:=copy 20 20
def raiseBy:=advance 20 7
def branch:= Plot.test 23 17 remain (Plot.test 24 20 (Plot.test 23 25 remain raiseBy) raiseBy)
def outside (i:Nat):=i<20 ∨ i=21 ∨ 26<i
def find:=clear 26 ⋈ₛ load 20 26 45 ⋈ₛ load 23 20 1 ⋈ₛ load 24 17 5 ⋈ₛ load 25 17 31 ⋈ₛ branch
def cost (N:Nat):=109*N+22

theorem choose (s:Slots) (start:s 17=D+11*N) (count:s 19=N)
    (a:s 20=45*N) (b:s 23=46*N) (c:s 24=D+16*N) (e:s 25=D+42*N):
    ∃t,Paint branch s t (11*N+9) ∧ t 20=shift D N ∧ ∀j,outside j→t j=s j:=by
  have keep:Paint remain s s 1:=by
    have r:=Paint.act s (.mov (.reg 20) (.reg 20))
    have eq:action s (.mov (.reg 20) (.reg 20))=s:=by
      funext i;by_cases hi:i=20 <;>simp [action,write,Foreign.Weave.target,result,port,hi]
    rw [eq] at r;exact r
  by_cases h:s 23≤s 17
  · exact ⟨s,(Paint.branch_yes (d':=.test 24 20 (.test 23 25 remain raiseBy) raiseBy)
      h keep).le (by omega),by unfold shift;split <;>omega,fun _ _=>rfl⟩
  by_cases k:s 24≤s 20 ∧ s 23≤s 25
  · have w:=Paint.branch_yes (d':=raiseBy) k.1 (Paint.branch_yes (d':=raiseBy) k.2 keep)
    exact ⟨s,(Paint.branch_no (c':=remain) (i:=23) (j:=17) (by omega) w).le (by omega),
      by unfold shift;split <;>omega,fun _ _=>rfl⟩
  obtain ⟨t,r,p,g⟩:=addMany s 20 7 (by decide) (by decide)
  rw [count] at r p
  refine ⟨t,?_,by unfold shift;split <;>omega,fun j off=>g j (by unfold outside at off;omega)
      (by unfold outside at off;omega)⟩
  apply (Paint.branch_no (c':=remain) (i:=23) (j:=17) (d':=.test 24 20
    (.test 23 25 remain raiseBy) raiseBy) (n:=11*N+7) (by omega) _).le (by omega)
  by_cases lt:s 24≤s 20
  · exact (Paint.branch_yes (d':=raiseBy) lt
      (Paint.branch_no (c':=remain) (i:=23) (j:=25) (by omega) r)).le (by omega)
  exact (Paint.branch_no (c':=.test 23 25 remain raiseBy) (i:=24) (j:=20)
      (by omega) r).le (by omega)

theorem issue (s:Slots) (start:s 17=D+11*N) (count:s 19=N):
    ∃t,Paint find s t (cost N) ∧ t 20=shift D N ∧ ∀j,outside j→t j=s j:=by
  let u:=write s 26 0
  have h:Paint (clear 26) s u 1:=.act _ _
  have u19:u 19=N:=by simp [u,write,count]
  obtain ⟨a,g1,p1,h1⟩:=plus u 20 26 45 (by decide) (by decide)
  have a19: a 19=N:=(h1 19 (by decide) (by decide)).trans u19
  obtain ⟨b,g2,p2,h2⟩:=plus a 23 20 1 (by decide) (by decide)
  have b19:b 19=N:=(h2 19 (by decide) (by decide)).trans a19
  obtain ⟨c,g3,p3,h3⟩:=plus b 24 17 5 (by decide) (by decide)
  have c19:c 19=N:=(h3 19 (by decide) (by decide)).trans b19
  obtain ⟨d,g4,p4,h4⟩:=plus c 25 17 31 (by decide) (by decide)
  have d19:d 19=N:=(h4 19 (by decide) (by decide)).trans c19
  have b17:b 17=D+11*N:=by rw [h2 17 (by decide) (by decide),h1 17 (by decide) (by decide)];simp [u,write,start]
  have c17:c 17=D+11*N:=(h3 _ (by decide) (by decide)).trans b17
  have d17:d 17=D+11*N:=(h4 _ (by decide) (by decide)).trans c17
  rw [u19] at g1 p1;rw [a19] at g2 p2;rw [b19,b17] at p3;rw [b19] at g3;rw [c19,c17] at p4;rw [c19] at g4
  simp [u,write] at p1
  obtain ⟨t,r,w,p⟩:=choose d d17 d19
    (by rw [h4 20 (by decide) (by decide),h3 20 (by decide) (by decide),h2 20 (by decide) (by decide),p1])
    (by rw [h4 23 (by decide) (by decide),h3 23 (by decide) (by decide)];omega)
    (by rw [h4 24 (by decide) (by decide)];omega) (by omega)
  refine ⟨t,(h.join (g1.join (g2.join (g3.join (g4.join r))))).le (by unfold cost;omega),w,?_⟩
  intro j off
  rw [p _ off]
  unfold outside at off
  rw [h4 _ (by omega) (by omega),h3 _ (by omega) (by omega),h2 _ (by omega)
    (by omega),h1 _ (by omega) (by omega)]
  simp [u,write,show j≠26 by omega]

theorem run (L:Lines b pc (emit find pc) prog) (atPC:σ.pc.val=pc)
    (pos:0<N) (start:index σ 17=D+11*N) (count:index σ 19=N)
    (size:Capped (index σ) n) (sm:Small b (n+cost N)):
    ∃τ q,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) q ∧ q≤cost N ∧
      τ.pc.val=pc+width find ∧ index τ 20=shift D N ∧
      (∀j,Small b j→outside j→index τ j=index σ j) ∧ τ.data=σ.data ∧ τ.out=σ.out:=by
  obtain ⟨u,k,r,m⟩:=issue _ start count
  have high:Small b (peak find):=sm.down (by
    have v:peak find=26:=by decide
    unfold cost;omega)
  obtain ⟨τ,q,ev,bill,endAt,ok,data,out⟩:=realize (C:=C) (I:=I) (H:=H) k L high atPC size sm
  exact ⟨τ,q,ev,bill,endAt,(ok 20 (high.down (by decide))).trans r,
    fun j sj g=>(ok _ sj).trans (m _ g),data,out⟩

#print axioms run
end Selector
end WordAudit.Clock.Agenda
