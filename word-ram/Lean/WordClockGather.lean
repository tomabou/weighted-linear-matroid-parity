import WordClockTrimmed
import WordAuditPaper
import WordAuditStroke

namespace WordAudit.Clock.Gather
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 600000
set_option maxRecDepth 2400
variable {s u:Slots} {i j q p k:Nat} {xs:List Nat} {name:Nat→Nat}



def pickup:=read 16 6 ⋈ₛ inc 16 ⋈ₛ read 9 16 ⋈ₛ inc 16 ⋈ₛ read 16 16 ⋈ₛ inc 16 ⋈ₛ read 16 16
def record:=copy 10 16 ⋈ₛ emitAt 8 10 ⋈ₛ inc 8
def unchanged:=copy 6 6
def select:=Plot.test 9 15 (Plot.test 15 9 record unchanged) unchanged
def step:=pickup ⋈ₛ select ⋈ₛ inc 6
def gather:=Plot.loop 6 7 step
def safe (i:Nat):=i≠6 ∧ i≠8 ∧ i≠9 ∧ i≠10 ∧ i≠16

/-- A native read follows the active-axis forward link, the two
header suffixes, then the descriptor's second word. -/
structure Cell (s:Slots) (order slot:Nat) (ok:Bool) (lo hi h d:Nat) :Prop where
  a₀:16<order
  a₁:16<h
  a₂:16<d
  head:s order=h
  mark:(s (h+1)=s 15 ↔ ok=true)
  dest:s (h+2)=d
  value:s (d+1)=slot
  clean:∀i,lo≤i→i<hi→i≠order∧i≠h+1∧i≠h+2∧i≠d+1

def Entry (s:Slots) (order slot:Nat) (ok:Bool) (lo hi:Nat):=∃h d,Cell s order slot ok lo hi h d

variable {lo hi l h d:Nat} {ok:Bool}

theorem read_run (e:Cell s (s 6) l ok lo hi h d):
    ∃t,Paint pickup s t 7 ∧ t 16=l ∧ (t 9=t 15 ↔ ok=true) ∧
      ∀i,i≠9→i≠16→t i=s i:=by
  let a:=write s 16 (s (s 6))
  let b:=write a 16 (a 16+1)
  let c:=write b 9 (b (b 16))
  let u:=write c 16 (c 16+1)
  let v:=write u 16 (u (u 16))
  let w:=write v 16 (v 16+1)
  let t:=write w 16 (w (w 16))
  have g1:Paint (read 16 6) s a 1:=.act _ _
  have g2:Paint (inc 16) a b 1:=.act _ _
  have g3:Paint (read 9 16) b c 1:=.act _ _
  have g4:Paint (inc 16) c u 1:=.act _ _
  have g5:Paint (read 16 16) u v 1:=.act _ _
  have g6:Paint (inc 16) v w 1:=.act _ _
  have g7:Paint (read 16 16) w t 1:=.act _ _
  have hc:=e.a₁;have dc:=e.a₂
  have b₀:b 16=h+1:=by simp [b,a,write,e.head]
  have c₀:c 9=s (h+1):=by
    unfold c;rw [b₀];simp [b,a,write,show h+1≠16 by omega]
  have u₀:u 16=h+2:=by simp [u,c,write,b₀]
  have v₀:v 16=d:=by
    unfold v;rw [u₀];simp [u,c,b,a,write,show h+2≠16 by omega,show h+2≠9 by omega,e.dest]
  have w₀:w 16=d+1:=by simp [w,write,v₀]
  refine ⟨t,g1.join (g2.join (g3.join (g4.join (g5.join (g6.join g7))))),?_,?_,?_⟩
  · unfold t;rw [w₀];simp [w,v,u,c,b,a,write,show d+1≠16 by omega,show d+1≠9 by omega,e.value]
  · have r:t 9=c 9:=by simp [t,w,v,u,write]
    have z:t 15=s 15:=by simp [t,w,v,u,c,b,a,write]
    rw [r,z,c₀];exact e.mark
  intro i h₁ h₂;simp [t,w,v,u,c,b,a,write,h₁,h₂]

theorem take_run (low:16<s 8):
    ∃t,Paint record s t 3 ∧ t 8=s 8+1 ∧ t (s 8)=s 16 ∧ t 10=s 16 ∧
      ∀i,i≠8→i≠10→i≠s 8→t i=s i:=by
  let a:=write s 10 (s 16)
  let b:=write a (a 8) (a 10)
  let t:=write b 8 (b 8+1)
  have p:Paint (copy 10 16) s a 1:=.act _ _
  have q:Paint (emitAt 8 10) a b 1:=.act _ _
  have r:Paint (inc 8) b t 1:=.act _ _
  refine ⟨t,p.join (q.join r),?_,?_,?_,?_⟩
  all_goals simp [t,b,a,write] <;>grind

theorem stay (s:Slots) : Paint unchanged s s 1:=by
  have h:=Paint.act s (.mov (.reg 6) (.reg 6))
  have same:action s (.mov (.reg 6) (.reg 6))=s:=by
    funext i;by_cases hi:i=6 <;>simp [action,write,Foreign.Weave.target,result,port,hi]
  rw [same] at h
  exact h

theorem step_run (e:Entry s (s 6) l ok lo hi) (low:16<s 8):
    ∃t,Paint step s t 14 ∧ t 6=s 6+1 ∧
      (if ok then t 8=s 8+1 ∧ t (s 8)=l ∧ t 10=l else t 8=s 8 ∧ t 10=s 10) ∧
      ∀i,safe i→(i≠s 8 ∨ ok=false)→t i=s i:=by
  obtain ⟨_,_,c⟩:=e
  obtain ⟨v,r,val,test,keep⟩:=read_run c
  have v6:=keep 6 (by decide) (by decide)
  have v8:=keep 8 (by decide) (by decide)
  cases ok with
  | false=>
    have skip:Paint select v v 6:=by
      by_cases lt:v 15<v 9
      · exact (Paint.branch_no (c':=.test 15 9 record unchanged) lt (stay v)).le (by decide)
      exact (Paint.branch_yes (i:=9) (j:=15) (d':=unchanged) (by omega)
        (Paint.branch_no (i:=15) (j:=9) (c':=record) (by simp at test;omega) (stay v))).le (by decide)
    refine ⟨_,r.join (skip.join (Paint.act v (.inc 6))),?_,?_,?_⟩
    · simp [action,write,Foreign.Weave.target,result,v6]
    · simp [action,write,Foreign.Weave.target,v8,keep 10 (by decide) (by decide)]
    intro i si _
    simp [action,write,Foreign.Weave.target,si.1,keep i si.2.2.1 si.2.2.2.2]
  | true=>
    obtain ⟨y,w,out,put,current,fixed⟩:=take_run (s:=v) (by omega)
    have t:=test.mpr rfl
    have yes:Paint select v y 6:=(Paint.branch_yes (i:=9) (j:=15) (d':=unchanged) (by omega)
      (Paint.branch_yes (i:=15) (j:=9) (d':=unchanged) (by omega) w)).le (by decide)
    refine ⟨_,r.join (yes.join (Paint.act y (.inc 6))),?_,?_,?_⟩
    · simp [action,write,Foreign.Weave.target,result,fixed 6 (by decide) (by decide) (by omega),v6]
    · rw [v8,val] at put
      simp [action,write,Foreign.Weave.target,out,v8,current,put,val,show s 8≠6 by omega]
    intro i si off
    simp [action,write,Foreign.Weave.target,si.1,fixed i si.2.1 si.2.2.2.1
      (by simp at off;omega),keep i si.2.2.1 si.2.2.2.2]

#print axioms step_run
end WordAudit.Clock.Gather
