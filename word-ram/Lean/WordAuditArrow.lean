import WordAuditVenue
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

def shiftBy (h i k:Nat) := copy i (h+5) ⋈ₛ times i h k
def addresses (h:Nat) := copy 7 9 ⋈ₛ shiftBy h 10 65 ⋈ₛ shiftBy h 25 61 ⋈ₛ
  shiftBy h 26 16 ⋈ₛ copy 9 7

theorem arrow (lo:26<h) (free:i≤26) (ne:i≠9)
    (start:s (h+5)+N=D) (size:s h=N) (k:Nat) :
    ∃t,Paint (shiftBy h i k) s t (k*(4*N+2)+2) ∧ t i+N=D+k*N ∧
      ∀v,v≠i→v≠9→t v=s v:=by
  let x:=write s i (s (h+5))
  have cp:Paint (copy i (h+5)) s x 1:=.act _ _
  obtain ⟨y,run,eq,keep⟩:=scalar x ne (j:=h) (by omega) (by omega) k
  have pin:x h=N:=by simp [x,write,show h≠i by omega,size]
  rw [pin] at eq run
  refine ⟨y,(cp.join run).le (by omega),?_,?_⟩
  · rw [eq,show x i=s (h+5) by simp [x,write]];omega
  intro j xj yj
  rw [keep _ xj yj];simp [x,write,xj]

def addressPrice (N:Nat) := 568*N+292

theorem place (lo:26<h) (start:s (h+5)+N=D) (size:s h=N) :
    ∃v,Paint (addresses h) s v (addressPrice N) ∧
      v 10=saveAt D N ∧ v 25=deckSlot D N ∧ v 26=D+15*N ∧
      ∀i,i≠7→i≠10→i≠25→i≠26→v i=s i:=by
  let x:=write s 7 (s 9)
  have push:Paint (copy 7 9) s x 1:=.act _ _
  have cap:x (h+5)+N=D:=by simp [x,write,show h+5≠7 by omega,start]
  have width:x h=N:=by simp [x,write,show h≠7 by omega,size]
  obtain ⟨t,a,u,keep⟩:=arrow lo (i:=10) (by decide) (by decide) cap width 65
  obtain ⟨r,b,v,safe⟩:=arrow lo (i:=25) (by decide) (by decide)
    (s:=t) (D:=D) (N:=N) (by rw [keep _ (by omega) (by omega),cap]) (by rw [keep _ (by omega) (by omega),width]) 61
  obtain ⟨w,c,z,last⟩:=arrow lo (i:=26) (by decide) (by decide)
    (s:=r) (D:=D) (N:=N) (by rw [safe _ (by omega) (by omega),keep _ (by omega) (by omega),cap])
    (by rw [safe _ (by omega) (by omega),keep _ (by omega) (by omega),width]) 16
  let y:=write w 9 (w 7)
  have pop:Paint (copy 9 7) w y 1:=.act _ _
  refine ⟨y,(push.join (a.join (b.join (c.join pop)))).le (by unfold addressPrice;omega),?_,?_,?_,?_⟩
  · change w 10=_
    rw [last 10 (by decide) (by decide),safe 10 (by decide) (by decide)]
    unfold saveAt;omega
  · change w 25=_
    rw [last 25 (by decide) (by decide)]
    unfold deckSlot;omega
  · change w 26=_;omega
  intro i a b c d
  by_cases eq:i=9
  · subst i
    change w 7=_
    rw [last _ (by decide) (by decide),safe _ (by decide) (by decide),keep _ (by decide) (by decide)]
    rfl
  simp [y,write,eq,last i d eq,safe i c eq,keep i b eq,x,a]

theorem times_peak (hi:i≤h+5) (lo:26<h) (k:Nat) : peak (times i h k)≤h+5:=by
  induction k with
  | zero=>simp [times,copy,peak,limit,bound,hi]
  | succ k ih=>simp [times,add,clear,count,inc,peak,limit,hi,ih];omega

theorem addresses_peak (lo:26<h) : peak (addresses h)≤h+5:=by
  have shift (i:Nat) (hi:i≤26) (k:Nat) : peak (shiftBy h i k)≤h+5:=by
    have upper:=times_peak (i:=i) (by omega) lo k
    simp [shiftBy,copy,peak,limit,bound,upper];omega
  have a:=shift 10 (by decide) 65
  have b:=shift 25 (by decide) 61
  have c:=shift 26 (by decide) 16
  simp [addresses,copy,peak,limit,bound,a,b,c];omega

#print axioms place
#print axioms addresses_peak
end WordAudit.Foreign.Weave
