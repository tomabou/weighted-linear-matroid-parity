import WordAuditLinear
import WordAuditArrow
namespace WordAudit.Foreign.Weave.WidthScan
open WordRAM WordRAM.Native WordRAM.Ordinary
open Probe (index set set_index setpc nextpc set_ok Lines)
open ParityCode Lean.Grind
set_option maxHeartbeats 600000
set_option maxRecDepth 3800
variable {s t y r:Slots} {N D n i z m v h:Nat} {xs:List Nat}


def fields (h:Nat): List Atom :=
  [.mov (.reg 9) (.reg 7),.mov (.reg 15) (.reg 16),.mov (.reg 19) (.reg h),
   .inc 10,.inc 10,.zero 11,.zero 24]

def issue (h:Nat):=copy 7 9 ⋈ₛ shiftBy h 10 12 ⋈ₛ linear (fields h) ⋈ₛ scan

def fee (N:Nat):=58*N+40

def quiet (i:Nat):=i≠7 ∧ i≠10 ∧ i≠11 ∧ i≠15 ∧ i≠18 ∧ i≠19 ∧ i≠24

theorem price (hdr:26<h) (start:s (h+5)+N=D) (size:s h=N)
    (small:26<D+11*N) (nd:xs.Nodup) (live:Live s D N xs) (limit:∀j∈xs,j<N):
    ∃y,Paint (issue h) s y (fee N) ∧ y 24=xs.length ∧ y 15=s 16 ∧ y 19=N ∧
      ∀i,quiet i→y i=s i:=by
  let x:=write s 7 (s 9)
  have save:Paint (copy 7 9) s x 1:=.act _ _
  have cap:x (h+5)+N=D:=by simp [x,write,show h+5≠7 by omega,start]
  have room:x h=N:=by simp [x,write,show h≠7 by omega,size]
  obtain ⟨u,pay,value,frame⟩:=arrow hdr (i:=10) (by decide) (by decide) cap room 12
  have off(i:Nat)(a:i≠7)(b:i≠10)(c:i≠9):u i=s i:=by
    rw [frame i b c]
    simp [x,write,a]
  let v:=feed u (fields h)
  have draw:Paint (linear (fields h)) u v 8:=linear_run _ _
  have pos:v 10=D+11*N+3*0+2:=by change u 10+2=_;omega
  have bound:v 19=N:=by
    simp [v,fields,feed,action,target,result,port,write,show h≠9 by omega,show h≠15 by omega,
      off h (by omega) (by omega) (by omega),size]
  have others (i:Nat) (q:quiet i):v i=s i:=by
    unfold quiet at q
    rcases q with ⟨a,b,c,d,e,f,g⟩
    by_cases eq:i=9
    · subst i
      change u 7=_
      rw [frame _ (by decide) (by decide)]
      rfl
    simp [v,fields,feed,action,target,result,port,write,eq,a,b,c,d,f,g,off]
  have data:Live v D N xs:=by
    intro z mz
    rw [others _ (by unfold quiet;omega)]
    exact live _ mz
  have zero:v 24=countTo xs 0:=by
    change 0=_
    have z (xs:List Nat): countTo xs 0=0:=by
      induction xs with
      | nil=>rfl
      | cons a xs ih=>unfold countTo at ih ⊢;simp
    exact (z _).symm
  obtain ⟨y,p,ct,correct⟩:=loop small nd data pos rfl bound zero (Nat.zero_add N)
  have same:countTo xs N=xs.length:=by
    unfold countTo
    rw [List.filter_eq_self.mpr (fun j h=>decide_eq_true (limit _ h))]
  refine ⟨y,(save.join (pay.join (draw.join p))).le (by unfold fee;omega),ct.trans same,?_,
    (correct _ (by unfold keeps;decide)).trans bound,?_⟩
  · rw [correct _ (by unfold keeps;decide)]
    change u 16=_
    exact off _ (by decide) (by decide) (by decide)
  intro i q
  exact (correct _ (by unfold keeps;unfold quiet at q;omega)).trans (others _ q)

theorem peak_ok (hdr:26<h):peak (issue h)≤h+5:=by
  have a:=times_peak (i:=10) (by omega) hdr 12
  simp only [issue,copy,shiftBy,fields,linear,scan,act,read,inc,peak,limit,bound]
  omega

#print axioms price
end WordAudit.Foreign.Weave.WidthScan
