import WordAuditScope
import WordAuditSeed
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

def stride (i j k:Nat) := copy i j ⋈ₛ times i 4 k

theorem line (s:Slots) (ne:i≠9) (nx:i≠4) (j k:Nat) :
    ∃t,Paint (stride i j k) s t (k*(4*s 4+2)+2) ∧ t i=s j+k*s 4 ∧
      ∀v,v≠i→v≠9→t v=s v:=by
  let x:=write s i (s j)
  have cp:Paint (copy i j) s x 1:=.act _ _
  obtain ⟨t,run,v,keep⟩:=scalar x ne (by decide) nx k
  have eq:x 4=s 4:=by simp [x,write,Ne.symm nx]
  rw [eq] at v run
  refine ⟨t,(cp.join run).le (by omega),by rw [v];simp [x,write],?_⟩
  intro v x' y'
  rw [keep v x' y'];simp [x,write,x']

def setup := stride 12 10 5 ⋈ₛ times 12 18 3 ⋈ₛ stride 3 12 6 ⋈ₛ
  copy 14 3 ⋈ₛ inc 14 ⋈ₛ stride 15 14 1

def root (g a:Nat) := a+5*len g
def stopAt (g a:Nat) := root g a+3*depth (6*g)+6*len g
def firstAt (g a:Nat) := stopAt g a+1
def nextAt (g a:Nat) := firstAt g a+len g

theorem arranged (h:s 10=a) (n:s 4=len g) (d:s 18=depth (6*g)) (pos:0<g) :
    ∃t,Paint setup s t (3000*g) ∧
      Begin t (stopAt g a) a (root g a) (firstAt g a) (nextAt g a) (depth (6*g)) ∧
      ∀i,26<i→t i=s i:=by
  obtain ⟨r,e,eq,save⟩:=line s (i:=12) (by decide) (by decide) 10 5
  obtain ⟨t,f,st,safe⟩:=scalar r (i:=12) (j:=18) (by decide) (by decide) (by decide) 3
  obtain ⟨u,m,lim,keep⟩:=line t (i:=3) (by decide) (by decide) 12 6
  let v:=write u 14 (u 3)
  let z:=write v 14 (u 3+1)
  have cp:Paint (copy 14 3) u v 1:=.act _ _
  have up:Paint (inc 14) v z 1:=.act _ _
  obtain ⟨y,o,val,stable⟩:=line z (i:=15) (by decide) (by decide) 14 1
  have main:t 12=root g a+3*depth (6*g):=by rw [st,eq,h,n,save 18 (by decide) (by decide),d];rfl
  have four:t 4=len g:=by rw [safe 4 (by decide) (by decide),save 4 (by decide) (by decide),n]
  have k4:z 4=len g:=by
    change u 4=_
    rw [keep 4 (by decide) (by decide),four]
  have u3:u 3=stopAt g a:=by rw [lim,main,four];rfl
  have back(i:Nat)(sm:i≠14)(sm':i≠15)(ne:i≠9):y i=u i:=by
    rw [stable i sm' ne]
    simp [z,v,write,sm]
  obtain ⟨le,lt⟩:=exact_size pos
  rw [k4] at o
  rw [four] at m
  rw [save 18 (by decide) (by decide),d] at f
  rw [n] at e
  refine ⟨y,(e.join (f.join (m.join (cp.join (up.join o))))).le (by omega),⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [back 3 (by decide) (by decide) (by decide),u3]
  · rw [back 10 (by decide) (by decide) (by decide),keep 10 (by decide) (by decide),
      safe 10 (by decide) (by decide),save 10 (by decide) (by decide),h]
  · rw [back 12 (by decide) (by decide) (by decide),keep 12 (by decide) (by decide),main]
  · rw [stable 14 (by decide) (by decide),show z 14=u 3+1 by rfl,u3];rfl
  · rw [val,k4,show z 14=u 3+1 by rfl,u3,Nat.one_mul];rfl
  · rw [back 18 (by decide) (by decide) (by decide),keep 18 (by decide) (by decide),
      safe 18 (by decide) (by decide),save 18 (by decide) (by decide),d]
  intro i hi
  rw [back i (by omega) (by omega) (by omega),keep i (by omega) (by omega),
    safe i (by omega) (by omega),save i (by omega) (by omega)]

#print axioms arranged
end WordAudit.Foreign.Weave
