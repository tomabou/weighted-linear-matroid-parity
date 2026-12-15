import WordClockWire
namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5200
variable {s t:Slots} {p d a b n m D N base off low high z i j k:Nat}
  {xs:List Nat} {ptr label:Nat→Nat}

/-! The clock's temporary alias shadow is already retired. Only the
descriptor's second word (not the pointer to its header) is changed. -/
def mirror:=emitAt 13 15 ⋈ₛ inc 13 ⋈ₛ inc 13 ⋈ₛ inc 15
def reflect:=Plot.loop 13 14 mirror
def clean (i:Nat):=i≠13 ∧ i≠15
theorem mirrorOnce (l:26<s 13):
    ∃t,Paint mirror s t 4 ∧ t 13=s 13+2 ∧ t 15=s 15+1 ∧ t (s 13)=s 15 ∧
      ∀i,clean i→i≠s 13→t i=s i:=by
  let x:=write s (s 13) (s 15)
  let y:=write x 13 (x 13+1)
  let z:=write y 13 (y 13+1)
  let t:=write z 15 (z 15+1)
  have a:Paint (emitAt 13 15) s x 1:=.act _ _
  have b:Paint (inc 13) x y 1:=.act _ _
  have c:Paint (inc 13) y z 1:=.act _ _
  have d:Paint (inc 15) z t 1:=.act _ _
  refine ⟨t,a.join (b.join (c.join d)),?_,?_,?_,?_⟩ <;>
    simp [t,x,y,z,write,clean] <;>grind

theorem mirrorAll (l:26<d) (addr:s 13=d) (tag:s 15=p) (cap:s 14=d+2*N):
    ∃t,Paint reflect s t (6*N+1) ∧ (∀i<N,t (d+2*i)=p+i) ∧
      ∀j,clean j→(∀i<N,j≠d+2*i)→t j=s j:=by
  induction N generalizing s d p with
  | zero=>exact ⟨s,⟨1,.done (by omega),by omega⟩,by simp,fun _ _ _=>rfl⟩
  | succ N ih=>
    obtain ⟨v,x,y,a,e,r⟩:=mirrorOnce (s:=s) (by omega)
    rw [addr,tag] at e
    rw [addr] at r
    obtain ⟨t,b,f,g⟩:=ih (s:=v) (d:=d+2) (p:=p+1) (by omega) (by omega) (by omega)
      (by rw [r 14 (by unfold clean;decide) (by omega)];omega)
    refine ⟨t,(Paint.more (i:=13) (j:=14) (by omega) x b).le (by omega),?_,?_⟩
    · intro i mi
      cases i with
      | zero=>rw [Nat.mul_zero,Nat.add_zero,Nat.add_zero,g d (by unfold clean;omega)
          (by intros;omega),e]
      | succ i=>rw [show d+2*i.succ=d+2+2*i by omega,f i (by omega)];omega
    intro j ok avoid
    rw [g _ ok (fun i h=>by have:=avoid (i+1) (by omega);omega),
      r _ ok (by simpa using avoid 0 (by omega))]

def extract:=read 10 6 ⋈ₛ emitAt 11 10 ⋈ₛ inc 11 ⋈ₛ inc 10 ⋈ₛ
  Plot.op (.mov (.ptr 11) (.ptr 10)) ⋈ₛ inc 11 ⋈ₛ inc 6 ⋈ₛ inc 6 ⋈ₛ inc 6 ⋈ₛ inc 8
def stream:=Plot.loop 8 9 extract
def fixed (i:Nat):=i≠6 ∧ i≠8 ∧ i≠10 ∧ i≠11

theorem first (_l:26<s 6) (h:26<s 11) (addr:s (s 6)=a) (tag:s (a+1)=p)
    (gap:26<a) (aside:a+1<s 11):
    ∃t,Paint extract s t 10 ∧ t 6=s 6+3 ∧ t 8=s 8+1 ∧ t 11=s 11+2 ∧
      t (s 11)=a ∧ t (s 11+1)=p ∧
      ∀j,fixed j→j≠s 11→j≠s 11+1→t j=s j:=by
  let u:=write s 10 a
  let v:=write u (s 11) a
  let w:=write v 11 (s 11+1)
  let x:=write w 10 (a+1)
  let y:=write x (s 11+1) p
  let z:=write y 11 (s 11+2)
  let t₀:=write z 6 (s 6+1)
  let t₁:=write t₀ 6 (s 6+2)
  let t₂:=write t₁ 6 (s 6+3)
  let t:=write t₂ 8 (s 8+1)
  have a₀:Paint (read 10 6) s u 1:=by unfold u;rw [←addr];exact .act _ _
  have a₁:Paint (emitAt 11 10) u v 1:=.act _ _
  have a₂:Paint (inc 11) v w 1:=by
    have e:v 11=s 11:=by simp [v,u,write,show 11≠s 11 by omega]
    unfold w;rw [←e];exact .act _ _
  have a₃:Paint (inc 10) w x 1:=by
    have e:w 10=a:=by simp [w,v,u,write,show 10≠s 11 by omega]
    unfold x;rw [←e];exact .act _ _
  have a₄:Paint (.op (.mov (.ptr 11) (.ptr 10))) x y 1:=by
    have e:x 11=s 11+1:=rfl
    have f:x (x 10)=p:=by
      change x (a+1)=p
      simp [x,w,v,u,write,tag,show a+1≠10 by omega,show a+1≠11 by omega,show a+1≠s 11 by omega]
    unfold y;rw [←f,←e];exact .act _ _
  have a₅:Paint (inc 11) y z 1:=by
    have e:y 11=s 11+1:=by simp [y,x,w,write,show 11≠s 11+1 by omega]
    unfold z;rw [show s 11+2=y 11+1 by omega];exact .act _ _
  have a₆:Paint (inc 6) z t₀ 1:=by
    have e:z 6=s 6:=by simp [z,y,x,w,v,u,write,show 6≠s 11 by omega,show 6≠s 11+1 by omega]
    unfold t₀;rw [←e];exact .act _ _
  have a₇:Paint (inc 6) t₀ t₁ 1:=.act _ _
  have a₈:Paint (inc 6) t₁ t₂ 1:=.act _ _
  have a₉:Paint (inc 8) t₂ t 1:=by
    have e:t₂ 8=s 8:=by simp [t₂,t₁,t₀,z,y,x,w,v,u,write,show 8≠s 11 by omega,show 8≠s 11+1 by omega]
    unfold t;rw [←e];exact .act _ _
  have run:=a₀.join (a₁.join (a₂.join (a₃.join (a₄.join (a₅.join (a₆.join (a₇.join (a₈.join a₉))))))))
  refine ⟨t,run,rfl,rfl,rfl,?_,?_,?_⟩ <;>
    simp [t,t₂,t₁,t₀,z,y,x,w,v,u,write,fixed] <;>grind


def Rows (s:Slots) (src:Nat) (xs:List Nat) (ptr:Nat→Nat):=
  ∀j i,xs[j]?=some i→s (src+3*j)=ptr i

def Data (s:Slots) (base:Nat) (xs:List Nat) (ptr label:Nat→Nat):=
  ∀j i,xs[j]?=some i→s (base+2*j)=ptr i ∧ s (base+2*j+1)=label i

theorem pull (r:Rows s (s 6) xs ptr) (low:26<s 6) (gap:s 6+3*xs.length≤s 11)
    (endAt:s 8+xs.length=s 9)
    (labels:∀i∈xs,26<ptr i ∧ ptr i+1<s 11 ∧ s (ptr i+1)=label i) :
    ∃t,Paint stream s t (12*xs.length+1) ∧ t 11=s 11+2*xs.length ∧ Data t (s 11) xs ptr label ∧
      ∀i,fixed i→(i<s 11 ∨ s 11+2*xs.length≤i)→t i=s i:=by
  induction xs generalizing s with
  | nil=>
    simp only [List.length_nil,Nat.add_zero] at endAt
    exact ⟨s,⟨1,.done (by omega),by omega⟩,rfl,by intro _ _ h;simp at h,fun _ _ _=>rfl⟩
  | cons i xs ih=>
    rw [List.length_cons] at endAt gap
    obtain ⟨a,b,c⟩:=labels i (List.mem_cons_self ..)
    obtain ⟨v,e,z,y,x,w,f,g⟩:=first low (by omega) (r 0 i rfl) c a b
    have tail:Rows v (v 6) xs ptr:=by
      intro j k h
      have lt:j<xs.length:=(List.getElem?_eq_some_iff.mp h).choose
      rw [z,show s 6+3+3*j=s 6+3*(j+1) by omega,g _ (by unfold fixed;omega) (by omega) (by omega)]
      exact r (j+1) k (by simpa using h)
    have rest (k) (mk:k∈xs):26<ptr k ∧ ptr k+1<v 11 ∧ v (ptr k+1)=label k:=by
      obtain ⟨aa,bb,cc⟩:=labels k (List.mem_cons_of_mem _ mk)
      exact ⟨aa,by omega,(g _ (by unfold fixed;omega) (by omega) (by omega)).trans cc⟩
    have nine:=g 9 (by unfold fixed;decide) (by omega) (by omega)
    obtain ⟨t,go,last,out,keep⟩:=ih tail (by omega) (by omega) (by omega) rest
    rw [List.length_cons]
    refine ⟨t,(Paint.more (i:=8) (j:=9) (by omega) e go).le (by omega),by omega,?_,?_⟩
    · intro j k h
      cases j with
      | zero=>
        have eq:i=k:=by simpa using h
        simp only [Nat.mul_zero,Nat.add_zero]
        rw [keep _ (by unfold fixed;omega) (.inl (by omega)),
          keep (s 11+1) (by unfold fixed;omega) (.inl (by omega)),w,f,eq];exact ⟨rfl,rfl⟩
      | succ j=>
        rw [show s 11+2*j.succ=v 11+2*j by omega]
        exact out j k (by simpa using h)
    intro j ok off
    rw [keep _ ok (by omega),g _ ok (by omega) (by omega)]

#print axioms pull
end WordAudit.Clock.Agenda.Send
