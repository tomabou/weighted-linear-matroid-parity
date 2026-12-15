import WordClockTemplateCount
import WordClockPrimerWarm
namespace WordAudit.Clock.Agenda.Carousel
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


open Primer (moved tick zeroed)
variable {xLen:Nat}

def reserve (i:Nat):=i<3 ∨ 26<i ∧ i≠27 ∧ i≠32 ∧ i≠33 ∧ i≠34
structure Ticket (s:Slots) (D N p g xLen:Nat):Prop where
  begin:s 27=D+15*N
  stop:s 32=D+15*N+xLen
  atEnd:s 33=p+N
  size:s 34=g
def obtainTicket:=plusBy 27 17 19 4 ⋈ₛ plusBy 32 27 18 1 ⋈ₛ copy 33 20

theorem pointing (u0:Slots) (base:u0 17=D+11*N) (num:u0 19=N) (len:u0 18=xLen)
    (aliasEnd:u0 20=p+N) (small:xLen≤N):
    ∃t,Paint obtainTicket u0 t (20*N+16) ∧ t 27=D+15*N ∧ t 32=D+15*N+xLen ∧ t 33=p+N ∧
     ∀i,reserve i→t i=u0 i:=by
  obtain ⟨u1,p1,e1,r1⟩:=addBy u0 27 17 19 4 (by decide) (by decide) (by decide)
  rw [num] at p1 e1
  rw [base] at e1
  obtain ⟨u2,p2,e2,r2⟩:=addBy u1 32 27 18 1 (by decide) (by decide) (by decide)
  rw [r1 18 (by decide) (by decide),len] at p2 e2
  rw [e1] at e2
  obtain ⟨u3,p3,e3,r3⟩:=moved u2 33 20
  rw [r2 20 (by decide) (by decide),r1 20 (by decide) (by decide),aliasEnd] at e3
  refine ⟨u3,(p1.join (p2.join (p3))).le (by omega),?_,?_,?_,?_⟩
  · rw [r3 27 (by decide),r2 27 (by decide) (by decide),e1];omega
  · rw [r3 32 (by decide),e2];omega
  · rw [e3]
  intro i m0;unfold reserve at m0
  rw [r3 _ (by omega),r2 _ (by omega) (by omega),r1 _ (by omega) (by omega)]

def bootstrap (h:Nat):=WordAudit.Clock.Template.Census.prepare h ⋈ₛ obtainTicket ⋈ₛ recover h ⋈ₛ copy 34 16

theorem written (lo:34<h) (start:s (h+5)+N=D) (size:s h=N) (num:s 1=N)
    (low:34<D+11*N) (first:s (D+63*N)=z) (last:s (D+63*N+1)=z+m)
    (small:m≤N) (eqg:z+m+2*m=g) (ptr:s 20=p+N) (xs:List Nat)
    (uniq:xs.Nodup) (fit:∀i∈xs,i<N) (short:xs.length≤N)
    (tags:WordAudit.Clock.Template.Census.Tags s D N xs):
    ∃t,Paint (bootstrap h) s t (378*N+352) ∧ Ticket t D N p g xs.length ∧ ∀i,reserve i→t i=s i:=by
  obtain ⟨u,a,b,c,d,k⟩:=WordAudit.Clock.Template.Census.setup s xs uniq fit (by omega) tags h lo start num
  obtain ⟨v,e,m1,m2,m3,f⟩:=pointing u b d c ((k _ (by unfold WordAudit.Clock.Template.Census.free;decide)).trans ptr) short
  have same(i:Nat)(free:reserve i):v i=s i:=
    (f i free).trans (k i (by unfold reserve at free;unfold WordAudit.Clock.Template.Census.free;omega))
  obtain ⟨w,j,dim,keep⟩:=recover_run (h:=h) (by omega)
    (show v (h+5)+N=D by rw [same _ (by unfold reserve;omega),start]) 
    ((same _ (by unfold reserve;omega)).trans size) (by omega)
    ((same _ (by unfold reserve;omega)).trans first) ((same _ (by unfold reserve;omega)).trans last) small
  obtain ⟨t,r,y,q⟩:=moved w 34 16
  refine ⟨t,(a.join (e.join (j.join r))).le (by unfold cacheCost WordAudit.Clock.Template.Census.cost;omega),
    ⟨?_,?_,?_,y.trans (dim.trans eqg)⟩,?_⟩
  · rw [q _ (by decide),keep _ (by decide) (by decide) (by decide) (by decide),m1]
  · rw [q _ (by decide),keep _ (by decide) (by decide) (by decide) (by decide),m2]
  · rw [q _ (by decide),keep _ (by decide) (by decide) (by decide) (by decide),m3]
  intro i z
  have x:=z;unfold reserve at x
  rw [q _ (by omega),keep _ (by omega) (by omega) (by omega) (by omega),same i z]

theorem bootstrap_peak (lo:34<h):peak (bootstrap h)≤h+5:=by
  have a:=WordAudit.Clock.Template.Census.extent h lo
  have b:peak obtainTicket≤34:=by decide
  have c:=recover_peak (h:=h) (by omega)
  have d:peak (copy 34 16)≤34:=by decide
  change max (peak (WordAudit.Clock.Template.Census.prepare h))
    (max (peak obtainTicket) (max (peak (recover h)) (peak (copy 34 16))))≤_
  omega
#print axioms written
end WordAudit.Clock.Agenda.Carousel
