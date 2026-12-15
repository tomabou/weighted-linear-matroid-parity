import WordAuditScanPrice
import WordAuditPrime
namespace WordAudit.Foreign.Weave.WidthScan
open WordRAM WordRAM.Native WordRAM.Ordinary
open Probe (index set set_index setpc nextpc set_ok Lines)
open ParityCode Lean.Grind
set_option maxHeartbeats 600000
set_option maxRecDepth 3800
variable {s t y r:Slots} {N D n i z m v h:Nat} {xs:List Nat}


def stash (h:Nat) := copy 13 17 ⋈ₛ recover h ⋈ₛ copy 17 13 ⋈ₛ issue h

def rate (N:Nat):= 1+(cacheCost N+(1+fee N))

def saved (i:Nat):=quiet i ∧ i≠13 ∧ i≠16

theorem peakStash (hdr:26<h):peak (stash h)≤h+5:=by
  have cost:=peak_ok hdr
  have use:=recover_peak hdr
  simp only [stash,copy,peak,limit,bound]
  omega

variable {g:Nat}
theorem charged (hdr:26<h) (start:s (h+5)+N=D) (size:s h=N)
    (small:26<D+11*N) (nd:xs.Nodup) (live:Live s D N xs) (limit:∀j∈xs,j<N)
    (first:s (D+63*N)=g) (last:s (D+63*N+1)=g+m) (thin:m≤N) :
    ∃y,Paint (stash h) s y (rate N) ∧ y 24=xs.length ∧ y 15=g+m+2*m ∧ y 19=N ∧
      ∀i,saved i→y i=s i:=by
  let x:=write s 13 (s 17)
  have backup:Paint (copy 13 17) s x 1:=.act _ _
  have cap:x (h+5)+N=D:=by simp [x,write,show h+5≠13 by omega,start]
  have room:x h=N:=by simp [x,write,show h≠13 by omega,size]
  obtain ⟨u,pay,value,frame⟩:=recover_run (m:=m) (g:=g) hdr cap room (by omega)
    (by simp [x,write,show D+63*N≠13 by omega,first])
    (by simp [x,write,show D+63*N+1≠13 by omega,last]) thin
  let v:=write u 17 (u 13)
  have reset:Paint (copy 17 13) u v 1:=.act _ _
  have keep (i:Nat) (a:i≠7)(b:i≠13)(c:i≠16)(d:i≠18):v i=s i:=by
    by_cases eq:i=17
    · subst i
      change u 13=_
      rw [frame 13 (by decide) (by decide) (by decide) (by decide)]
      rfl
    simp [v,x,write,a,b,c,d,eq,frame]
  have head:v (h+5)+N=D:=by rw [keep _ (by omega) (by omega) (by omega) (by omega),start]
  have sz:v h=N:=by rw [keep _ (by omega) (by omega) (by omega) (by omega),size]
  have match₀:Live v D N xs:=by
    intro z mz
    rw [keep _ (by omega) (by omega) (by omega) (by omega)]
    exact live z mz
  obtain ⟨t,p,length,dims,bound,quietly⟩:=price hdr head sz small nd match₀ limit
  refine ⟨t,backup.join (pay.join (reset.join p)),length,dims.trans value,bound,?_⟩
  rintro i ⟨q,l,r⟩
  exact (quietly i q).trans (keep i q.1 l r (by unfold quiet at q;omega))

#print axioms charged
end WordAudit.Foreign.Weave.WidthScan
