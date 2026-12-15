import WordClockPrimerUtil
import WordClockVault
namespace WordAudit.Clock.Agenda.Shelf.Transient
open WordAudit.Clock.Agenda.Primer
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 2400000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}



open Shelf (height span lbuf rbuf mark links cells)
open WordAudit.Foreign.Agenda (seed)
open WordAudit.Clock.Template (plusBy addBy)
variable {g h z m p q:Nat}
set_option linter.unusedSectionVars false



open FieldCPU.Repair.Reseat.LabelMap (restoreLoop restoreCell)
def fixed (i:Nat):Prop:=i≠10 ∧ i≠11
theorem back (a:26<s 10):
    ∃t,Paint restoreCell s t 3 ∧ t 10=s 10+1 ∧ t 11=s 11+1 ∧ t (s 10)=s (s 11) ∧
      ∀i,fixed i→i≠s 10→t i=s i:=by
  let v:=write s (s 10) (s (s 11))
  let w:=write v 10 (v 10+1)
  let t:=write w 11 (w 11+1)
  have a₀:Paint (.op (.mov (.ptr 10) (.ptr 11))) s v 1:=.act _ _
  have b₀:Paint (inc 10) v w 1:=.act _ _
  have c₀:Paint (inc 11) w t 1:=.act _ _
  refine ⟨t,a₀.join (b₀.join c₀),?_,?_,?_,?_⟩
  all_goals simp [t,w,v,write,fixed];grind

theorem restored (a:26<p) (hi:26<q) (e:p+n≤q∨q+n≤p) (left:s 10=p) (right:s 11=q) (last:s 26=p+n):
    ∃t,Paint restoreLoop s t (5*n+1) ∧ (∀i<n,t (p+i)=s (q+i)) ∧
      ∀i,fixed i→(i<p ∨ p+n≤i)→t i=s i:=by
  induction n generalizing p q s with
  | zero=>exact ⟨s,⟨1,.done (by omega),by omega⟩,by simp,fun _ _ _=>rfl⟩
  | succ n ih=>
    obtain ⟨y,Z,v,w,l,stay⟩:=back (s:=s) (by omega)
    rw [left,right] at l
    rw [left] at stay
    obtain ⟨t,T,c,k⟩:=ih (p:=p+1) (q:=q+1) (s:=y)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by rw [stay 26 (by unfold fixed;decide) (by omega),last];omega)
    refine ⟨t,(Paint.more (i:=10) (j:=26) (by omega) Z T).le (by omega),?_,?_⟩
    · intro i h
      cases i with
      | zero=>
        simp only [Nat.add_zero]
        exact (k p (by unfold fixed;omega) (by omega)).trans l
      | succ i=>
        rw [show p+(i+1)=p+1+i by omega,show q+(i+1)=q+1+i by omega,c i (by omega)]
        exact stay _ (by unfold fixed;omega) (by omega)
    intro i f l
    exact (k i f (by omega)).trans (stay i f (by omega))


def safe (i:Nat):Prop:=i<21 ∨ 26<i
def vault (D N:Nat):=D+103*N
def prep (h:Nat):=copy 23 9 ⋈ₛ plusBy 24 (h+5) 1 43 ⋈ₛ plusBy 25 24 1 61 ⋈ₛ copy 9 23 ⋈ₛ copy 21 10 ⋈ₛ copy 22 11

theorem prepared (u0:Slots) (num:u0 1=N) (base:u0 (h+5)+N=D) (lo:26<h):
    ∃t,Paint (prep h) u0 t (416*N+216) ∧ t 24=cells D N ∧ t 25=vault D N ∧
      t 21=u0 10 ∧ t 22=u0 11 ∧ ∀i,safe i→t i=u0 i:=by
  obtain ⟨u1,p1,e1,r1⟩:=moved u0 23 9
  obtain ⟨u2,p2,e2,r2⟩:=addBy u1 24 (h+5) 1 43 (by decide) (by decide) (by decide)
  rw [r1 1 (by decide),num] at p2 e2
  rw [r1 (h+5) (by omega)] at e2
  obtain ⟨u3,p3,e3,r3⟩:=addBy u2 25 24 1 61 (by decide) (by decide) (by decide)
  rw [r2 1 (by decide) (by decide),r1 1 (by decide),num] at p3 e3
  rw [e2] at e3
  obtain ⟨u4,p4,e4,r4⟩:=moved u3 9 23
  rw [r3 23 (by decide) (by decide),r2 23 (by decide) (by decide),e1] at e4
  obtain ⟨u5,p5,e5,r5⟩:=moved u4 21 10
  rw [r4 10 (by decide),r3 10 (by decide) (by decide),r2 10 (by decide) (by decide),r1 10 (by decide)] at e5
  obtain ⟨u6,p6,e6,r6⟩:=moved u5 22 11
  rw [r5 11 (by decide),r4 11 (by decide),r3 11 (by decide) (by decide),r2 11 (by decide) (by decide),r1 11 (by decide)] at e6
  refine ⟨u6,(p1.join (p2.join (p3.join (p4.join (p5.join (p6)))))).le (by omega),?_,?_,?_,?_,?_⟩
  · rw [r6 24 (by decide),r5 24 (by decide),r4 24 (by decide),r3 24 (by decide) (by decide),e2];unfold cells;omega
  · rw [r6 25 (by decide),r5 25 (by decide),r4 25 (by decide),e3];unfold vault;omega
  · rw [r6 21 (by decide),e5]
  · rw [e6]
  intro i m0;unfold safe at m0
  by_cases id:i=9
  · subst i;rw [r6 _ (by decide),r5 _ (by decide),e4]
  rw [r6 _ (by omega),r5 _ (by omega),r4 _ (by omega),r3 _ (by omega) (by omega),r2 _ (by omega) (by omega),r1 _ (by omega)]

def direct (dst src:Nat):=copy 10 dst ⋈ₛ copy 11 src ⋈ₛ copy 23 9 ⋈ₛ plusBy 26 dst 1 2 ⋈ₛ copy 9 23

theorem directed (u0:Slots) {dst src:Nat} (ds:dst=24∨dst=25) (ss:src=24∨src=25) (num:u0 1=N) (a:u0 dst=p) (b₀:u0 src=q):
    ∃t,Paint (direct dst src) u0 t (8*N+10) ∧ t 10=p ∧ t 11=q ∧ t 26=p+2*N ∧
      ∀i,i≠26→i≠23→fixed i→t i=u0 i:=by
  obtain ⟨u1,p1,e1,r1⟩:=moved u0 10 dst
  rw [a] at e1
  obtain ⟨u2,p2,e2,r2⟩:=moved u1 11 src
  rw [r1 src (by omega),b₀] at e2
  obtain ⟨u3,p3,e3,r3⟩:=moved u2 23 9
  rw [r2 9 (by decide),r1 9 (by decide)] at e3
  obtain ⟨u4,p4,e4,r4⟩:=addBy u3 26 dst 1 2 (by decide) (by decide) (by decide)
  rw [r3 1 (by decide),r2 1 (by decide),r1 1 (by decide),num] at p4 e4
  rw [r3 dst (by omega),r2 dst (by omega),r1 dst (by omega),a] at e4
  obtain ⟨u5,p5,e5,r5⟩:=moved u4 9 23
  rw [r4 23 (by decide) (by decide),e3] at e5
  refine ⟨u5,(p1.join (p2.join (p3.join (p4.join (p5))))).le (by omega),?_,?_,?_,?_⟩
  · rw [r5 10 (by decide),r4 10 (by decide) (by decide),r3 10 (by decide),r2 10 (by decide),e1]
  · rw [r5 11 (by decide),r4 11 (by decide) (by decide),r3 11 (by decide),e2]
  · rw [r5 26 (by decide),e4]
  intro i h₁ h₂ m0;unfold fixed at m0
  by_cases id:i=9
  · subst i;exact e5
  rw [r5 _ (by omega),r4 _ (by omega) (by omega),r3 _ (by omega),r2 _ (by omega),r1 _ (by omega)]

def finish:=copy 10 21 ⋈ₛ copy 11 22
def script (h dst src:Nat):=prep h ⋈ₛ direct dst src ⋈ₛ restoreLoop ⋈ₛ finish
def cost (N:Nat):=434*N+229
theorem block {dst src:Nat} (ds:dst=24∨dst=25) (ss:src=24∨src=25)
    (num:s 1=N) (base:s (h+5)+N=D) (lo:26<h) (hp:26<p) (hq:26<q)
    (e:p+2*N≤q∨q+2*N≤p)
    (dstP:∀v:Slots,v 24=cells D N→v 25=vault D N→v dst=p)
    (srcQ:∀v:Slots,v 24=cells D N→v 25=vault D N→v src=q):
    ∃t,Paint (script h dst src) s t (cost N) ∧ (∀i<2*N,t (p+i)=s (q+i)) ∧
      ∀i,safe i→(i<p ∨ p+2*N≤i)→t i=s i:=by
  obtain ⟨v,a,j,l,n,m,A⟩:=prepared s num base lo
  obtain ⟨y,c,p₀,q₀,r₀,B⟩:=directed v ds ss ((A 1 (by unfold safe;decide)).trans num) (dstP v j l) (srcQ v j l)
  obtain ⟨z,d,copied,K⟩:=restored hp hq e p₀ q₀ r₀
  obtain ⟨u,e₀,b₀,E⟩:=moved z 10 21
  obtain ⟨t,f₀,b₁,F⟩:=moved u 11 22
  refine ⟨t,(a.join (c.join (d.join (e₀.join f₀)))).le (by unfold cost;omega),?_,?_⟩
  · intro i r
    rw [F _ (by omega),E _ (by omega),copied i r,B _ (by omega) (by omega) (by unfold fixed;omega),
      A _ (by unfold safe;omega)]
  intro i si r
  by_cases ten:i=10
  · subst i
    rw [F _ (by decide),b₀,K _ (by unfold fixed;decide) (by omega),B _ (by decide) (by decide) (by unfold fixed;decide),n]
  by_cases eleven:i=11
  · subst i
    rw [b₁,E _ (by decide),K _ (by unfold fixed;decide) (by omega),B _ (by decide) (by decide) (by unfold fixed;decide),m]
  have fi:fixed i:=⟨ten,eleven⟩
  unfold safe at si
  rw [F _ eleven,E _ ten,K _ fi r,B _ (by omega) (by omega) fi,A _ si]
#print axioms block
end WordAudit.Clock.Agenda.Shelf.Transient
