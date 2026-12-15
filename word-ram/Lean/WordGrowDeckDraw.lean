import WordAuditStash
import WordAuditConduit
/-! Build the release sweep deck by reading the old ordered header pointers.
No oracle for its cardinality or entries: first scan the live-label cells. -/
namespace WordAudit.Foreign.Weave.Decking
open WordRAM WordRAM.Native WordRAM.Ordinary
open Probe (index Lines)
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200
variable {s t:Slots} {N D n g m h:Nat} {xs:List Nat} {name:Nat→Nat}

def populate (h:Nat):Plot:=copy 12 16 ⋈ₛ WidthScan.stash h ⋈ₛ addresses h ⋈ₛ copyDeck ⋈ₛ
   copy 16 12 ⋈ₛ clear 2

def cost (N:Nat):=5000*(N+1)

def stays (i:Nat):Prop:=i=1 ∨ 3≤i∧i≤6 ∨ i=9 ∨ i=14 ∨ i=16 ∨ 27≤i

theorem peak_ok (lo:26<h) : peak (populate h)≤h+5:=by
  have a:=WidthScan.peakStash lo
  have b:=addresses_peak lo
  have c:peak copyDeck=26:=rfl
  simp only [populate,copy,clear,peak,limit,bound,c]
  omega

theorem timesLen (i j k:Nat):width (times i j k)=5*k+1:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [times,width,ih,show width (add i j)=5 by rfl]
    omega

theorem popLen (h:Nat):width (populate h)=1158:=by
  simp only [populate,WidthScan.stash,WidthScan.issue,recover,addresses,shiftBy,width,timesLen]
  rfl

theorem transport (hi:∀i,26<i→t i=s i)
    (old:Catalog s (D+15*N) (D+60*N) name xs):
    Catalog t (D+15*N) (D+60*N) name xs:=by
  have l:=old.lo
  refine ⟨l,old.upper,?_⟩
  intro j i mem
  obtain ⟨a,b,c⟩:=old.lookup j i mem
  rw [hi (D+15*N+j) (by omega),hi _ a]
  exact ⟨a,b,c⟩

theorem draw (hdr:26<h) (start:s (h+5)+N=D) (size:s h=N)
    (low:26<D+11*N) (nd:(xs.map name).Nodup) (live:WidthScan.Live s D N (xs.map name))
    (below:∀j∈xs.map name,j<N) (first:s (D+63*N)=g) (last:s (D+63*N+1)=g+m)
    (thin:m≤N) (len:xs.length≤N) (cat:Catalog s (D+15*N) (D+60*N) name xs) :
    ∃t,Paint (populate h) s t (cost N) ∧ t 15=g+m+2*m ∧ t 25=D+60*N ∧
      t 24=D+60*N+xs.length ∧ t 2=0 ∧ (∀j i,xs[j]?=some i→t (D+60*N+j)=name i) ∧
      ∀i,stays i→(i<D+60*N ∨ D+61*N≤i)→t i=s i:=by
  let x:=write s 12 (s 16)
  have save:Paint (copy 12 16) s x 1:=.act _ _
  have cap:x (h+5)+N=D:=by simp [x,write,show h+5≠12 by omega,start]
  have room:x h=N:=by simp [x,write,show h≠12 by omega,size]
  have lit:WidthScan.Live x D N (xs.map name):=by
    intro z hz
    simp only [x,write,show D+11*N+3*z+2≠12 by omega,ite_false]
    exact live z hz
  obtain ⟨y,scan,len₀,count,_,safe⟩:=WidthScan.charged (m:=m) (g:=g) hdr cap room low nd lit below
    (by simp [x,write,show D+63*N≠12 by omega,first])
    (by simp [x,write,show D+63*N+1≠12 by omega,last]) thin
  rw [List.length_map] at len₀
  have keep (i:Nat) (li:26<i):y i=s i:=by
    rw [safe _ (by unfold WidthScan.saved WidthScan.quiet;omega)]
    simp [x,write,show i≠12 by omega]
  obtain ⟨u,shift,_,dst,src,frame⟩:=place hdr (s:=y) (D:=D) (N:=N)
    (by rw [keep _ (by omega),start]) (by rw [keep _ (by omega),size])
  have uh (i:Nat) (li:26<i):u i=s i:=
    (frame _ (by omega) (by omega) (by omega) (by omega)).trans (keep _ li)
  obtain ⟨v,step,p,q,data,lastF⟩:=copy_run (transport uh cat) src dst
    ((frame 24 (by decide) (by decide) (by decide) (by decide)).trans len₀)
  let w:=write v 16 (v 12)
  let t:=write w 2 0
  have reset:Paint (copy 16 12) v w 1:=.act _ _
  have wipe:Paint (clear 2) w t 1:=.act _ _
  have f (i:Nat) (si:Safe i) (off:i<D+60*N ∨ D+61*N≤i) (a:i≠25):v i=y i:=by
    rw [lastF i si (by omega),frame _ (by unfold Safe Quiet at si;omega)
      (by unfold Safe Quiet at si;omega) a (by unfold Safe Quiet at si;omega)]
  refine ⟨t,(save.join (scan.join (shift.join (step.join (reset.join wipe))))).le
    (by unfold cost WidthScan.rate cacheCost WidthScan.fee addressPrice;omega),?_,p,q,rfl,?_,?_⟩
  · exact (f 15 (by unfold Safe Quiet;decide) (.inl (by omega)) (by decide)).trans count
  · intro j i m
    simp only [t,w,write,show D+60*N+j≠2 by omega,show D+60*N+j≠16 by omega,ite_false]
    exact data j i m
  intro i a off
  unfold stays at a
  by_cases e:i=16
  · subst i
    change v 12=s 16
    rw [f 12 (by unfold Safe Quiet;decide) (.inl (by omega)) (by decide),
      safe _ (by unfold WidthScan.saved WidthScan.quiet;decide)]
    rfl
  simp only [t,w,write,e,show i≠2 by omega,ite_false]
  rw [f _ (by unfold Safe Quiet;omega) off (by omega),
    safe _ (by unfold WidthScan.saved WidthScan.quiet;omega)]
  simp [x,write,show i≠12 by omega]

#print axioms draw
end WordAudit.Foreign.Weave.Decking
