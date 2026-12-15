import WordClockWire
import WordSpotPlan
namespace WordAudit.Clock.Agenda.Send
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
open Cycle (loc)
set_option maxHeartbeats 820000
set_option maxRecDepth 5200
variable {s t:Slots} {p d a b n m D N base off low high z i j k:Nat}
  {xs:List Nat} {ptr label:Nat→Nat}

structure Input (s:Slots) (D N p:Nat) (xs:List Nat) (name:Nat→Nat):Prop where
  regs:Mounted s D N p xs.length
  pos:0<N
  size:3*xs.length≤N
  names:∀i∈xs,name i<N
  cells:Rows s (D+53*N+2) xs (pointer D N name)
  half:∀i∈xs,s (pointer D N name i+1)=p+name i

variable {name:Nat→Nat}

def safe (D N j:Nat):Prop:=
  (j<6 ∨ 26<j ∧ j≤36 ∨ 45<j) ∧
  (∀i<N,j≠D+57*N+2*i+1) ∧
  (j<D+112*N ∨ D+116*N≤j)

structure Output (s t:Slots) (D N p:Nat) (xs:List Nat) (name:Nat→Nat):Prop where
  layout:Layout t D N xs.length
  half:Data t (D+112*N) xs (pointer D N name) (fun i=>p+name i)
  full:Data t (D+114*N) xs (pointer D N name) (fun i=>p+N+name i)
  keep:∀j,safe D N j→t j=s j

def doubleCode:=script opening ⋈ₛ stream ⋈ₛ reflect ⋈ₛ script changeover ⋈ₛ stream ⋈ₛ script ending
def doubleFee (N:Nat):=600*N+120


def firstCode:=script opening ⋈ₛ stream ⋈ₛ reflect ⋈ₛ script changeover

structure Between (s t:Slots) (D N p:Nat) (xs:List Nat) (name:Nat→Nat):Prop where
  regs:Mounted t D N p xs.length
  addr:t 6=D+53*N+2
  init:t 8=D+80*N
  stage:t 11=D+114*N
  last:t 37=D+112*N+2*xs.length
  bound:t 9=D+80*N+xs.length
  again:Rows t (t 6) xs (pointer D N name)
  high:∀i∈xs,26<pointer D N name i ∧ pointer D N name i+1<t 11 ∧
    t (pointer D N name i+1)=p+N+name i
  half:Data t (D+112*N) xs (pointer D N name) (fun i=>p+name i)
  keep:∀j,safe D N j→t j=s j

theorem transferLow (pos:0<N)
    (y u:Slots)
    (keep:∀j,j<6 ∨ 26<j ∧ j≤36 ∨ 45<j→(∀z<N,j≠D+57*N+2*z+1)→u j=y j)
    (xs:List Nat) (p:Nat) (name:Nat→Nat)
    (e:Data y (D+112*N) xs (pointer D N name) (fun i=>p+name i)):
    Data u (D+112*N) xs (pointer D N name) (fun i=>p+name i):=by
  intro j i hit
  rw [keep (D+112*N+2*j) (by omega) (by intros;omega),
      keep (D+112*N+2*j+1) (by omega) (by intros;omega)]
  exact e _ _ hit

theorem reflectReady (e:Input s D N p xs name):
    ∃u,Paint firstCode s u (200*N+75) ∧ Between s u D N p xs name:=by
  have pos:=e.pos
  have len:=e.size
  obtain ⟨q,v,f,a,b,c,d,g,l,r,h⟩:=start e.regs
  have init:Rows q (q 6) xs (pointer D N name):=by
    rw [a]
    exact fun j i t=>(h _ (by omega)).trans (e.cells _ _ t)
  have tags (i) (m:i∈xs):26<pointer D N name i ∧ pointer D N name i+1<q 11 ∧
      q (pointer D N name i+1)=p+name i:=by
    have li:=e.names i m
    exact ⟨by unfold pointer;omega,by unfold pointer;omega,(h _ (by unfold pointer;omega)).trans (e.half i m)⟩
  obtain ⟨y,b₁,end₁,out₁,r₁⟩:=pull init (by omega) (by omega) (by omega) tags
  rw [d] at r₁ out₁ end₁
  have low (j:Nat) (sm:j<26) (ok:fixed j):y j=q j:=
    r₁ _ ok (.inl (by omega))
  obtain ⟨z,t,hi,k⟩:=mirrorAll (s:=y) (N:=N) (d:=D+57*N+1) (p:=p+N) (by omega)
    ((low _ (by decide) (by unfold fixed;decide)).trans g)
    ((low _ (by decide) (by unfold fixed;decide)).trans r)
    ((low _ (by decide) (by unfold fixed;decide)).trans l)
  have early (j) (ok:j=9 ∨ 17≤j ∧ j≤34):
      z j=q j:=by
    rw [k j (by unfold clean;omega) (by intros;omega)]
    exact r₁ j (by unfold fixed;omega) (by omega)
  have ready:Mounted z D N p xs.length:=by
    constructor<;>rw [early _ (by decide)]<;>exact (by cases f;assumption)
  obtain ⟨u,w,cfg,m₁,m₂,m₃,m₄,m₅⟩:=changePass ready
    ((k 11 (by unfold clean;decide) (by intros;omega)).trans end₁)
  have q9:z 9=D+80*N+xs.length:=(early _ (by decide)).trans c
  clear low a b g r l init tags early f c
  have keep (j) (ok:j<6 ∨ 26<j ∧ j≤36 ∨ 45<j)
      (clean:∀z<N,j≠D+57*N+2*z+1):u j=y j:=by
    rw [m₅ j (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact k j (by unfold Send.clean;omega) (fun i l=>by have:=clean i l;omega)
  have middle (j) (b₁:45<j) (b₂:j<D+57*N):u j=s j:=by
    rw [keep j (by omega) (by intros;omega),r₁ j (by unfold fixed;omega) (by omega),h j (by omega)]
  have again:Rows u (u 6) xs (pointer D N name):=by
    rw [m₁]
    intro j i hit
    have lt:j<xs.length:=(List.getElem?_eq_some_iff.mp hit).choose
    exact (middle _ (by omega) (by omega)).trans (e.cells _ _ hit)
  have all (i) (m:i∈xs):26<pointer D N name i ∧ pointer D N name i+1<u 11 ∧
      u (pointer D N name i+1)=p+N+name i:=by
    have hi':=e.names i m
    unfold pointer
    refine ⟨by omega,by omega,?_⟩
    rw [m₅ (D+57*N+2*name i+1) (by omega) (by omega) (by omega) (by omega) (by omega),
      show D+57*N+2*name i+1=D+57*N+1+2*name i by omega,hi _ hi']
  have count:u 9=D+80*N+xs.length:=(m₅ _ (by decide) (by decide) (by decide) (by decide)
    (by decide)).trans q9

  refine ⟨u,(v.join (b₁.join (t.join w))).le (by omega),cfg,m₁,m₂,m₃,m₄,count,again,all,?_,?_⟩
  · exact transferLow pos y u keep xs p name out₁
  clear v b₁ t w ready cfg m₁ m₂ m₃ m₄ m₅ again all hi q9 count end₁ out₁
  intro i si
  obtain ⟨a',b',c'⟩:=si
  rw [keep i a' b',r₁ i (by unfold fixed;omega) (by omega),h i (by omega)]

def finalCode:=stream ⋈ₛ script ending

theorem emitReady (p0:0<N) (len:3*xs.length≤N) (e:Between s t D N p xs name):
    ∃j,Paint finalCode t j (310*N+41) ∧ Output s j D N p xs name:=by
  obtain ⟨cfg,m₁,m₂,m₃,m₄,count,again,all,half,old⟩:=e
  obtain ⟨x,b₂,end₂,out₂,r₂⟩:=pull again (by omega) (by omega) (by omega) all
  rw [m₃] at r₂ out₂ end₂
  have fin:Mounted x D N p xs.length:=by
    have k (i) (ok:i=17 ∨ i=18 ∨ i=19 ∨ i=26 ∨ i=32 ∨ i=33 ∨ i=34):x i=t i:=
      r₂ i (by unfold fixed;omega) (by omega)
    constructor<;>rw [k _ (by decide)]<;>exact (by cases cfg;assumption)
  obtain ⟨j,b₃,state,keep⟩:=closePass fin ((r₂ 37 (by unfold fixed;decide) (by omega)).trans m₄) end₂

  refine ⟨j,(b₂.join b₃).le (by omega),state,?_,?_,?_⟩
  · intro l i hit
    have lt:l<xs.length:=(List.getElem?_eq_some_iff.mp hit).choose
    have clean (i) (lo:45<i) (hi:i<D+114*N):j i=t i:=
      (keep i (by omega)).trans (r₂ i (by unfold fixed;omega) (by omega))
    rw [clean (D+112*N+2*l) (by omega) (by omega),
      clean (D+112*N+2*l+1) (by omega) (by omega)]
    exact half _ _ hit
  · intro l i hit
    rw [keep (D+114*N+2*l) (by omega),keep (D+114*N+2*l+1) (by omega)]
    exact out₂ _ _ hit
  intro i si
  have ok:=si.1
  have far:=si.2.2
  rw [keep i ok,r₂ i (by unfold fixed;omega) (by omega),old _ si]

def bothCode:=firstCode ⋈ₛ finalCode
theorem double (e:Input s D N p xs name):
    ∃t,Paint bothCode s t (doubleFee N) ∧ Output s t D N p xs name:=by
  obtain ⟨v,r,f⟩:=reflectReady e
  obtain ⟨t,l,g⟩:=emitReady e.pos e.size f
  exact ⟨t,(r.join l).le (by unfold doubleFee;omega),g⟩
#print axioms double
end WordAudit.Clock.Agenda.Send
