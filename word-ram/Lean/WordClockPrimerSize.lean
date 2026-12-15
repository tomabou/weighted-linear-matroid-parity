import WordClockAtlas
import WordClockTemplateMeasure
import WordAuditRecoverFull
import WordAuditScale
import WordClockReceiver
namespace WordAudit.Clock.Agenda.Primer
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

def sizes := clear 5 ⋈ₛ inc 5 ⋈ₛ copy 4 5 ⋈ₛ clear 18 ⋈ₛ times 5 16 6 ⋈ₛ stretch

theorem computed (src:s 16=g) (pos:0<g) :
    ∃t,Paint sizes s t (200*g+32) ∧ t 4=span g ∧ t 18=height g ∧
      ∀i,i<3 ∨ (9<i ∧ i≠18) → t i=s i:=by
  let x:=write s 5 0
  let y:=write x 5 1
  let z:=write y 4 1
  let a:=write z 18 0
  have e:Paint (clear 5) s x 1:=.act _ _
  have e':Paint (inc 5) x y 1:=.act _ _
  have e'':Paint (copy 4 5) y z 1:=.act _ _
  have e''':Paint (clear 18) z a 1:=.act _ _
  obtain ⟨b,run,out,keep⟩:=scalar a (i:=5) (j:=16) (by decide) (by decide) (by decide) 6
  have ae:a 16=g:=src
  have eq:b 5=6*g+1:=by rw [out,ae,show a 5=1 by rfl];omega
  have init:b 4=2^0:=by rw [keep 4 (by decide) (by decide)];rfl
  have atD:b 18=0:=by rw [keep 18 (by decide) (by decide)];rfl
  let j:=height g
  obtain ⟨c,tail,width,dep,keep'⟩:=stretched (k:=j) eq init atD (by omega) (by simp [j,height])
  rw [Nat.zero_add] at width dep tail
  obtain ⟨_,le,lt,_⟩:=Shelf.small g pos
  change 2^j≤12*g at le
  change j+1≤2^j at lt
  rw [ae] at run
  refine ⟨c,(e.join (e'.join (e''.join (e'''.join (run.join tail))))).le
    (by omega),width,dep,?_⟩
  intro i hi
  rw [keep' i (by omega) (by omega) (by omega) (by omega),keep i (by omega) (by omega)]
  simp [a,z,y,x,write,show i≠18 by omega,show i≠4 by omega,show i≠5 by omega]

def parked:=copy 23 8 ⋈ₛ copy 24 9 ⋈ₛ copy 25 20
def pre (h:Nat):=recover h ⋈ₛ parked ⋈ₛ shiftBy h 10 43 ⋈ₛ sizes
def safe (i:Nat):=i≤2 ∨ i=19 ∨ 26<i
structure Held (s t:Slots):Prop where
  raw:t 23=s 8
  tail:t 24=s 9
  aliasEnd:t 25=s 20
  keep:∀i,safe i→t i=s i

theorem before (lo:26<h) (start:s (h+5)+N=D) (size:s h=N)
    (low:26<D+63*N) (first:s (D+63*N)=z) (last:s (D+63*N+1)=z+m)
    (small:m≤N) (eqg:z+m+2*m=g) (pos:0<g) (smallg:32*g≤N):
    ∃t,Paint (pre h) s t (600*N+430) ∧ t 10=Shelf.cells D N ∧ t 4=span g ∧
      t 18=height g ∧ Held s t:=by
  obtain ⟨v,r,c,w⟩:=recover_run lo start size low first last small
  have park:∃u,Paint parked v u 3 ∧ u 23=v 8 ∧ u 24=v 9 ∧ u 25=v 20 ∧
      ∀i,i≠23→i≠24→i≠25→u i=v i:=by
    refine ⟨_,⟨_,Draw.join (Draw.op _ (.mov (.reg 23) (.reg 8))) (Draw.join (Draw.op _ (.mov (.reg 24) (.reg 9))) (Draw.op _ (.mov (.reg 25) (.reg 20)))),by decide⟩,rfl,rfl,rfl,?_⟩
    intro i a b c;simp [action,Foreign.Weave.target,port,write,a,b,c]
  obtain ⟨u,k,ra,rb,rc,ke⟩:=park
  have high (i:Nat) (a:26<i):u i=s i:=
    (ke _ (by omega) (by omega) (by omega)).trans (w _ (by omega) (by omega) (by omega) (by omega))
  obtain ⟨y,d,a,f⟩:=arrow lo (i:=10) (by decide) (by decide)
    (show u (h+5)+N=D by rw [high _ (by omega),start]) ((high _ lo).trans size) 43
  have gt:y 16=g:=by rw [f _ (by decide) (by decide),ke _ (by decide) (by decide) (by decide),c,eqg]
  obtain ⟨t,o,l,m0,e⟩:=computed gt pos
  refine ⟨t,(r.join (k.join (d.join o))).le (by unfold cacheCost;omega),
    (e _ (by decide)).trans (by unfold Shelf.cells;omega),l,m0,?_,?_,?_,?_⟩
  · rw [e _ (by decide),f _ (by decide) (by decide),ra,w _ (by decide) (by decide) (by decide) (by decide)]
  · rw [e _ (by decide),f _ (by decide) (by decide),rb,w _ (by decide) (by decide) (by decide) (by decide)]
  · rw [e _ (by decide),f _ (by decide) (by decide),rc,w _ (by decide) (by decide) (by decide) (by decide)]
  intro i a;unfold safe at a
  rw [e _ (by omega),f _ (by omega) (by omega),ke _ (by omega) (by omega) (by omega),
      w _ (by omega) (by omega) (by omega) (by omega)]
#print axioms before
end WordAudit.Clock.Agenda.Primer
