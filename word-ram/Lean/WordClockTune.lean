import WordClockCard
import WordClockLabelsAt
namespace WordAudit.Clock.Agenda
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordRAM.FieldCPU.Repair.Reseat
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
set_option maxHeartbeats 690000
set_option maxRecDepth 3700
variable {b f pc n p q m k d laneStart top D N shift:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}

def grow:=Plot.loop 10 20 (inc 10 ⋈ₛ inc 22 ⋈ₛ inc 22 ⋈ₛ inc 22)
def tune:=copy 20 8 ⋈ₛ copy 21 13 ⋈ₛ copy 13 17 ⋈ₛ copy 10 21 ⋈ₛ copy 22 18 ⋈ₛ grow ⋈ₛ copy 23 22
def tuning (i:Nat):=i≠10 ∧ i≠13 ∧ i≠20 ∧ i≠21 ∧ i≠22 ∧ i≠23

theorem growClock (k:Nat) (s:Slots) (size:s 10+k=s 20):
    ∃t,Paint grow s t (6*k+1) ∧ t 22=loc (s 22) k ∧ ∀i,i≠10→i≠22→t i=s i:=by
  induction k generalizing s with
  | zero=>exact ⟨s,⟨_,.done (by omega),by decide⟩,rfl,fun _ _ _=>rfl⟩
  | succ k ih=>
    let a:=write s 10 (s 10+1)
    let b:=write a 22 (a 22+1)
    let c:=write b 22 (b 22+1)
    let d:=write c 22 (c 22+1)
    have g1:Paint (inc 10) s a 1:=.act _ _
    have g2:Paint (inc 22) a b 1:=.act _ _
    have g3:Paint (inc 22) b c 1:=.act _ _
    have g4:Paint (inc 22) c d 1:=.act _ _
    have z:d 10+k=d 20:=by simp [d,c,b,a,write];omega
    obtain ⟨t,ev,endAt,fixed⟩:=ih d z
    refine ⟨t,(Paint.more (i:=10) (j:=20) (by omega) (g1.join (g2.join (g3.join g4))) ev).le
      (by omega),?_,?_⟩
    · rw [endAt];simp [d,c,b,a,write,loc];omega
    intro i j y;rw [fixed _ j y];simp [d,c,b,a,write,j,y]

structure Prepared (s:Slots) (k:Nat) (t:Slots):Prop where
  r13:t 13=s 17
  r20:t 20=s 8
  r21:t 21=s 13
  r22:t 22=loc (s 18) k
  r23:t 23=loc (s 18) k
  keep:∀i,tuning i→t i=s i

def tuneFee (k:Nat):=6*k+7

theorem tuningClock (k:Nat) (s:Slots) (size:s 13+k=s 8):
    ∃t,Paint tune s t (tuneFee k) ∧ Prepared s k t:=by
  let a:=write s 20 (s 8)
  let b:=write a 21 (a 13)
  let c:=write b 13 (b 17)
  let d:=write c 10 (c 21)
  let e:=write d 22 (d 18)
  have g1:Paint (copy 20 8) s a 1:=.act _ _
  have g2:Paint (copy 21 13) a b 1:=.act _ _
  have g3:Paint (copy 13 17) b c 1:=.act _ _
  have g4:Paint (copy 10 21) c d 1:=.act _ _
  have g5:Paint (copy 22 18) d e 1:=.act _ _
  have z:e 10+k=e 20:=by simp [e,d,c,b,a,write,size]
  obtain ⟨u,r,out,safe⟩:=growClock k e z
  let t:=write u 23 (u 22)
  have g6:Paint (copy 23 22) u t 1:=.act _ _
  refine ⟨t,(g1.join (g2.join (g3.join (g4.join (g5.join (r.join g6)))))).le (by unfold tuneFee;omega),?_⟩
  have at13:=safe 13 (by decide) (by decide)
  have at20:=safe 20 (by decide) (by decide)
  have at21:=safe 21 (by decide) (by decide)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [t,at13,e,d,c,b,a,write]
  · simp [t,at20,e,d,c,b,a,write]
  · simp [t,at21,e,d,c,b,a,write]
  · simp [t,out,e,d,c,b,a,write]
  · simp [t,out,e,d,c,b,a,write]
  intro i ok
  have ⟨i10,i13,i20,i21,i22,i23⟩:=ok
  simp [t,write,i23,safe i i10 i22,e,d,c,b,a,i22,i10,i13,i21,i20]

#print axioms tuningClock
end WordAudit.Clock.Agenda
