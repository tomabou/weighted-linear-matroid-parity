import WordClockShift
import WordFieldDeckRestore
namespace WordAudit.Clock.Bind
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500
variable {b f pc n D N i j k:Nat} {s t u:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}

def lower:=copy 35 2 ⋈ₛ copy 36 3 ⋈ₛ copy 37 4 ⋈ₛ copy 38 5 ⋈ₛ copy 39 6 ⋈ₛ copy 40 9 ⋈ₛ clear 2
def raise:=copy 2 35 ⋈ₛ copy 3 36 ⋈ₛ copy 4 37 ⋈ₛ copy 5 38 ⋈ₛ copy 6 39 ⋈ₛ copy 9 40
def upper (h:Nat):=copy 19 1 ⋈ₛ Agenda.Selector.load 17 (h+5) 12 ⋈ₛ Agenda.Selector.load 21 17 48
def finish (h:Nat):=raise ⋈ₛ upper h

def low (i:Nat):Prop:=i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=9
def slot (i:Nat):=if i=9 then 40 else 33+i
def away (i:Nat):Prop:=i≠17 ∧ i≠19 ∧ i≠21 ∧ i≠22
theorem range (h:low i):35≤slot i ∧ slot i≤40:=by
  unfold low at h;unfold slot;split<;>omega

def Saved (s t:Slots):=∀i,low i→t (slot i)=s i

theorem prep (s:Slots):∃t,Paint lower s t 7 ∧ t 2=0 ∧ Saved s t ∧
    ∀i,i≠2 → (i<35 ∨ 40<i) → t i=s i:=by
  refine ⟨_,⟨_,Draw.join (Draw.op _ (.mov (.reg 35) (.reg 2)))
    (Draw.join (Draw.op _ (.mov (.reg 36) (.reg 3)))
    (Draw.join (Draw.op _ (.mov (.reg 37) (.reg 4)))
    (Draw.join (Draw.op _ (.mov (.reg 38) (.reg 5)))
    (Draw.join (Draw.op _ (.mov (.reg 39) (.reg 6)))
    (Draw.join (Draw.op _ (.mov (.reg 40) (.reg 9))) (Draw.op _ (.zero 2))))))),by decide⟩,rfl,?_,?_⟩
  · rintro i (rfl|rfl|rfl|rfl|rfl|rfl) <;>rfl
  intro i h v
  simp [action,Foreign.Weave.target,port,write,h,show i≠35 by omega,show i≠36 by omega,
    show i≠37 by omega,show i≠38 by omega,show i≠39 by omega,show i≠40 by omega]

theorem resume (s:Slots):∃t,Paint raise s t 6 ∧ (∀i,low i→t i=s (slot i)) ∧
    ∀i,¬low i→t i=s i:=by
  refine ⟨_,⟨_,Draw.join (Draw.op _ (.mov (.reg 2) (.reg 35)))
    (Draw.join (Draw.op _ (.mov (.reg 3) (.reg 36)))
    (Draw.join (Draw.op _ (.mov (.reg 4) (.reg 37)))
    (Draw.join (Draw.op _ (.mov (.reg 5) (.reg 38)))
    (Draw.join (Draw.op _ (.mov (.reg 6) (.reg 39)))
      (Draw.op _ (.mov (.reg 9) (.reg 40))))))),by decide⟩,?_,?_⟩
  · rintro i (rfl|rfl|rfl|rfl|rfl|rfl) <;>rfl
  intro i h;unfold low at h
  simp [action,Foreign.Weave.target,port,write,show i≠2 by omega,show i≠3 by omega,
    show i≠4 by omega,show i≠5 by omega,show i≠6 by omega,show i≠9 by omega]

variable {h:Nat}

theorem prepEnd (s:Slots) (wide:40<h) (base:s (h+5)+N=D) (num:s 1=N):
    ∃t,Paint (upper h) s t (68*N+7) ∧ t 17=D+11*N ∧ t 19=N ∧ t 21=D+59*N ∧
    ∀i,away i→t i=s i:=by
  let a:=write s 19 (s 1)
  have step:Paint (copy 19 1) s a 1:=.act _ _
  obtain ⟨y,first,k,yrest⟩:=Agenda.Selector.plus a 17 (h+5) 12 (by decide) (by decide)
  obtain ⟨v,next,l,rest⟩:=Agenda.Selector.plus y 21 17 48 (by decide) (by decide)
  have cnt:a 19=N:=num
  have n:y 19=N:=(yrest 19 (by decide) (by decide)).trans cnt
  have ptr:a (h+5)=s (h+5):=by simp [a,write,show h+5≠19 by omega]
  rw [ptr,cnt] at k
  rw [k,n] at l
  rw [cnt] at first
  rw [n] at next
  refine ⟨v,(step.join (first.join next)).le (by omega),?_,?_,by omega,?_⟩
  · rw [rest _ (by decide) (by decide)];omega
  · exact (rest _ (by decide) (by decide)).trans n
  intro i q;unfold away at q
  rw [rest _ (by omega) (by omega),yrest _ (by omega) (by omega)]
  simp [a,write,q.2.1]

def price (N:Nat):=68*N+13
theorem detach (a:Saved s t) (wide:40<h) (base:t (h+5)+N=D) (num:t 1=N):
    ∃u,Paint (finish h) t u (price N) ∧ u 17=D+11*N ∧ u 19=N ∧ u 21=D+59*N ∧
      (∀i,low i→u i=s i) ∧ ∀i,away i→¬low i→u i=t i:=by
  obtain ⟨v,r,x,y⟩:=resume t
  obtain ⟨u,d,z,w,q,e⟩:=prepEnd v wide (D:=D) (N:=N)
    (by rw [y _ (by unfold low;omega)];exact base) ((y 1 (by unfold low;decide)).trans num)
  refine ⟨u,(r.join d).le (by unfold price;omega),z,w,q,?_,fun i m l=>(e i m).trans (y i l)⟩
  intro i m
  exact (e _ (by unfold away;unfold low at m;omega)).trans ((x i m).trans (a i m))

#print axioms prep
#print axioms detach
end WordAudit.Clock.Bind
