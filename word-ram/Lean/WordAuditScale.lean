import WordAuditStroke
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

def times (i j:Nat) : Nat→Plot
  | 0=>copy i i
  | k+1=>add i j ⋈ₛ times i j k

theorem scalar (s:Slots) (ne:i≠9) (nz:j≠9) (diff:i≠j) (k:Nat) :
    ∃t,Paint (times i j k) s t (k*(4*s j+2)+1) ∧ t i=s i+k*s j ∧
      ∀v,v≠i→v≠9→t v=s v:=by
  induction k generalizing s with
  | zero=>
    let t:=write s i (s i)
    have h:Paint (copy i i) s t 1:=.act _ _
    refine ⟨t,h.le (by omega),by simp [t,write],?_⟩
    intro v x y
    simp [t,write,x]
  | succ k ih=>
    obtain ⟨x,run,inc,_,keep⟩:=addition s ne nz diff
    obtain ⟨y,pay,value,same⟩:=ih x
    have read:=keep j (Ne.symm diff) nz
    rw [read] at value pay
    refine ⟨y,(run.join pay).le (by rw [Nat.succ_mul k];omega),by rw [value,inc,Nat.succ_mul];omega,?_⟩
    intro v a b
    exact (same v a b).trans (keep v a b)

def nextPower := copy 6 4 ⋈ₛ add 4 6 ⋈ₛ inc 18
def stretch := Plot.loop 4 5 nextPower

theorem doubled (s:Slots) :
    ∃t,Paint nextPower s t (4*s 4+4) ∧ t 4=s 4*2 ∧ t 18=s 18+1 ∧
      ∀i,i≠4→i≠6→i≠9→i≠18→t i=s i:=by
  let x:=write s 6 (s 4)
  have cp:Paint (copy 6 4) s x 1:=.act _ _
  obtain ⟨y,run,inc,_,keep⟩:=addition x (i:=4) (j:=6) (by decide) (by decide) (by decide)
  let z:=write y 18 (y 18+1)
  have up:Paint (Weave.inc 18) y z 1:=.act _ _
  simp [x,write] at inc
  have eq:x 6=s 4:=rfl
  rw [eq] at run
  refine ⟨z,(cp.join (run.join up)).le (by omega),by simp [z,write,inc];omega,?_,?_⟩
  · simp [z,write,keep 18 (by decide) (by decide),x]
  intro i a b c d
  simp [z,write,d,keep i a c,x,b]

theorem stretched (co:s 5=m+1) (base:s 4=2^d) (atD:s 18=d)
    (pos:0<m) (target:d+k=m.log2+1) :
    ∃t,Paint stretch s t (4*(2^(d+k)-2^d)+6*k+1) ∧ t 4=2^(d+k) ∧ t 18=d+k ∧
      ∀i,i≠4→i≠6→i≠9→i≠18→t i=s i:=by
  induction k generalizing s d with
  | zero=>
    have hi:m<2^(m.log2+1):=Nat.lt_log2_self
    rw [←target,Nat.add_zero] at hi
    exact ⟨s,⟨_,.done (by omega),by omega⟩,base,atD,fun _ _ _ _ _=>rfl⟩
  | succ k ih=>
    have le:2^d≤m:=Nat.le_trans (Nat.pow_le_pow_right (by decide) (show d≤m.log2 by omega))
      (Nat.log2_self_le (by omega))
    obtain ⟨t,run,out,step,keep⟩:=doubled s
    have eq:t 4=2^(d+1):=by rw [Nat.pow_succ,out,base]
    obtain ⟨y,tail,width,height,stable⟩:=
      ih ((keep 5 (by decide) (by decide) (by decide) (by decide)).trans co)
        eq (step.trans (by rw [atD])) (by omega)
    have same:d+1+k=d+(k+1):=by omega
    rw [same] at tail width height
    have order:2^(d+1)≤2^(d+(k+1)):=Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at order tail
    refine ⟨y,(Paint.more (show s 4<s 5 by omega) run tail).le (by omega),width,height,?_⟩
    intro i a b c d
    exact (stable i a b c d).trans (keep i a b c d)

#print axioms stretched
end WordAudit.Foreign.Weave
