import WordClockPrimerPlug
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


def script (h:Nat):=pre h ⋈ₛ placement ⋈ₛ orientation ⋈ₛ finish ⋈ₛ sockets
def expense (N:Nat):=1040*N+620

structure Arranged (s t:Slots) (D N g p:Nat):Prop where
  first:t 6=s 8
  last:t 7=s 9
  zero:t 2=0
  base:t 11=Shelf.cells D N
  stop:t 12=Shelf.cells D N+(5*span g-5)
  active:t 8=seed (height g) (lbuf D N g) (rbuf D N g)
  r:t 13=rbuf D N g
  rEnd:t 14=rbuf D N g+span g
  begin:t 21=t 8
  edge:t 22=t 8+span g
  bank:t 17=D+57*N
  line:t 18=D+53*N
  aliasStart:t 24=p
  backup:t 25=D+56*N
  aliasEnd:t 26=p+N
  unchanged:∀i,safe i ∨ i=20→t i=s i

theorem arrange (lo:26<h) (start:s (h+5)+N=D) (size:s h=N) (num:s 19=N)
    (low:26<D+63*N) (first:s (D+63*N)=z) (last:s (D+63*N+1)=z+m)
    (small:m≤N) (eqg:z+m+2*m=g) (pos:0<g) (smallg:32*g≤N)
    (zero:s 2=0) (ptr:s 20=p+N) (maxp:p≤52*N):
    ∃t,Paint (script h) s t (expense N) ∧ Arranged s t D N g p:=by
  obtain ⟨v,a,k,l,r,q⟩:=before lo start size low first last small eqg pos smallg
  obtain ⟨w,b,j,pw,wKeep⟩:=place v k l r pos smallg
  obtain ⟨u,c,cells,buf,sel,sizeAt,uKeep⟩:=orient j pw
  obtain ⟨d,e,cursor,stop,active,b₁,b₂,head,tail,dKeep⟩:=finishAt u cells sizeAt buf sel pos smallg
  have fixed (i:Nat) (hi:keep i):d i=v i:=(dKeep _ hi).trans ((uKeep _ hi).trans (wKeep _ hi))
  have stayAt (i:Nat) (hi:safe i):d i=s i:=(fixed _ (.inl hi)).trans (q.keep _ hi)
  have u1:d 23=s 8:=(fixed 23 (by unfold keep;right;decide)).trans q.raw
  have u2:d 24=s 9:=(fixed 24 (by unfold keep;right;decide)).trans q.tail
  have u3:d 25=p+N:=(fixed 25 (by unfold keep;right;decide)).trans (q.aliasEnd.trans ptr)
  obtain ⟨t,o,g6,g7,g20,l17,l18,l24,l25,l26,z⟩:=plug d s u1 u2 u3 cursor
      ((stayAt 19 (by unfold safe;decide)).trans num) maxp
  have same (i:Nat) (hi:safe i):t i=s i:=(z _ (.inl hi)).trans (stayAt _ hi)
  have:=Shelf.small g pos
  refine ⟨t,(a.join (b.join (c.join (e.join o)))).le (by unfold expense;omega),
    g6,g7,(same _ (by unfold safe;decide)).trans zero,
    (z _ (by unfold stay safe;decide)).trans cursor,
    (z _ (by unfold stay safe;decide)).trans stop,
    (z _ (by unfold stay safe;decide)).trans active,
    (z _ (by unfold stay safe;decide)).trans b₁,
    (z _ (by unfold stay safe;decide)).trans b₂,
    ?_,?_,l17,l18,l24,l25,l26,?_⟩
  · rw [z _ (by unfold stay safe;decide),z _ (by unfold stay safe;decide),head]
  · rw [z _ (by unfold stay safe;decide),z _ (by unfold stay safe;decide),tail]
  intro i m
  rcases m with a|rfl
  · exact same _ a
  exact g20.trans ptr.symm

theorem upper (h:Nat) (lo:26<h):peak (script h)≤h+5:=by
  have a:=recover_peak lo
  have b:peak parked≤26:=by decide
  have c:peak sizes≤26:=by decide
  have d:peak placement≤26:=by decide
  have e:peak orientation≤26:=by decide
  have w:peak finish≤26:=by decide
  have k:peak sockets≤26:=by decide
  have y:peak (shiftBy h 10 43)≤h+5:=by
    have upper:=times_peak (i:=10) (by omega) lo 43
    simp [shiftBy,copy,peak,limit,bound,upper];omega
  change max (peak (pre h)) (max (peak placement) (max (peak orientation) (max (peak finish) (peak sockets)))) ≤ h+5
  have p:peak (pre h)≤h+5:=by
    change max (peak (recover h)) (max (peak parked) (max (peak (shiftBy h 10 43)) (peak sizes)))≤_
    omega
  exact Nat.max_le.mpr ⟨p,Nat.max_le.mpr ⟨Nat.le_trans d (by omega),Nat.max_le.mpr
    ⟨Nat.le_trans e (by omega),Nat.max_le.mpr ⟨Nat.le_trans w (by omega),Nat.le_trans k (by omega)⟩⟩⟩⟩
#print axioms arrange
end WordAudit.Clock.Agenda.Primer
