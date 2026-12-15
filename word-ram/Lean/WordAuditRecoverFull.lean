import WordAuditRecover
namespace WordAudit.Foreign.Weave
open WordRAM WordRAM.Native WordRAM.Ordinary
open Merge (Loaded)
open Agenda (agenda job seed)
open Bisect (tree)
open Probe (index set set_index setpc nextpc set_ok Lines)
open ParityCode Lean.Grind
set_option maxHeartbeats 1900000
set_option maxRecDepth 5700
variable {b f g a c e n h d p q t k i j m r u v w z X Y Z:Nat}
variable {xs ys zs:List Nat}

variable {s t' u':Slots} {c' d':Plot} {o:Atom} {pc:Nat}

variable {y:Slots} {l:Nat}

variable {D A T P Q:Nat}

variable {N:Nat}

open FiveIndexCost (depth)

theorem recover_full (lo:26<h) (start:s (h+5)+N=D) (size:s h=N)
    (low:26<D+63*N) (first:s (D+63*N)=g) (last:s (D+63*N+1)=g+m)
    (small:m≤N) :
    ∃v,Paint (recover h) s v (cacheCost N) ∧ v 16=g+m+2*m ∧ v 17=g ∧ v 18=g+m ∧
      ∀i,i≠7→i≠16→i≠17→i≠18→v i=s i:=by
  let x:=write s 7 (s 9)
  have save:Paint (copy 7 9) s x 1:=.act _ _
  have cap:x (h+5)+N=D:=by simp [x,write,show h+5≠7 by omega,start]
  have room:x h=N:=by simp [x,write,show h≠7 by omega,size]
  obtain ⟨u,pay,value,frame⟩:=arrow lo (i:=16) (by decide) (by decide) cap room 64
  have head:u 16=D+63*N:=by omega
  have off(i:Nat)(hi:26<i):u i=s i:=by
    rw [frame i (by omega) (by omega)]
    simp [x,write,show i≠7 by omega]
  have p:u (u 16)=g:=by rw [head,off _ low,first]
  have q:u (u 16+1)=g+m:=by rw [head,off _ (by omega),last]
  let y:=feed u grab
  have draw:Paint (linear grab) u y 6:=linear_run _ _
  have height:26<u 16:=by omega
  have reads:y 9=g ∧ y 16=g+m ∧ y 17=g ∧ y 18=g+m:=by
    simp [y,grab,feed,action,target,result,port,write,show u 16+1≠16 by omega,
      show u 16+1≠17 by omega,p,q]
  have held(i:Nat)(a:i≠9)(b:i≠16)(c:i≠17)(d:i≠18):y i=u i:=by
    simp [y,grab,feed,action,target,port,write,a,b,c,d]
  obtain ⟨j,r,alph,_,keep⟩:=unary (s:=y) (k:=m) (i:=16) (j:=18)
    (by decide) (by decide) (by decide) (by omega)
  let t:=write j 9 (j 17)
  have restore:Paint (copy 9 17) j t 1:=.act _ _
  have counter:t 9=g:=by rw [show t 9=j 17 by rfl,keep 17 (by decide) (by decide)];omega
  have rest:t 18=g+m:=by rw [show t 18=j 18 by rfl,keep 18 (by decide) (by decide)];omega
  obtain ⟨v,a,b,_,ret⟩:=unary (s:=t) (k:=m) (i:=16) (j:=18)
    (by decide) (by decide) (by decide) (by omega)
  let z:=write v 9 (v 7)
  have endAt:Paint (copy 9 7) v z 1:=.act _ _
  refine ⟨z,(save.join (pay.join (draw.join (r.join (restore.join (a.join endAt)))))).le
    (by unfold cacheCost;omega),?_,?_,?_,?_⟩
  · change v 16=_
    have eq:t 16=j 16:=rfl
    omega
  · have ep : v 17=t 17:=ret _ (by decide) (by decide)
    have eq : t 17=j 17:=rfl
    have get : j 17=y 17:=keep _ (by decide) (by decide)
    change z 17=g
    simpa only [z,write,show (17:Nat)≠9 by decide,ite_false,ep,eq,get] using reads.2.2.1
  · have ep : v 18=t 18:=ret _ (by decide) (by decide)
    change z 18=g+m
    simpa only [z,write,show (18:Nat)≠9 by decide,ite_false,ep] using rest
  intro i j7 j16 j17 j18
  by_cases eq:i=9
  · subst i
    change v 7=_
    rw [ret _ (by decide) (by decide),show t 7=j 7 by rfl,keep _ (by decide) (by decide),
      held _ (by decide) (by decide) (by decide) (by decide),frame _ (by decide) (by decide)]
    rfl
  simp [z,t,write,eq,ret i j16 eq,keep i j16 eq,held i eq j16 j17 j18,frame i j16 eq,x,j7]

#print axioms recover_full
end WordAudit.Foreign.Weave
