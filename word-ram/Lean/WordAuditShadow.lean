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

def cacheId (j:Nat) := if j=0 then 8 else if j<4 then j+10 else if j<7 then j+17 else 23

theorem range (j:Nat) : cacheId j≠10 ∧ (cacheId j=8 ∨ cacheId j=11 ∨ cacheId j=12 ∨
    cacheId j=13 ∨ (21≤cacheId j ∧ cacheId j<24)):=by
  unfold cacheId
  split<;>try omega
  split<;>try omega
  split<;>omega

theorem position {i:Nat} (sel:i=8 ∨ i=11 ∨ i=12 ∨ i=13 ∨ (21≤i ∧ i<24)) :
    ∃j<7,cacheId j=i:=by
  rcases sel with h|h|h|h|h
  · exact ⟨0,by decide,h.symm⟩
  · exact ⟨1,by decide,h.symm⟩
  · exact ⟨2,by decide,h.symm⟩
  · exact ⟨3,by decide,h.symm⟩
  exact ⟨i-17,by omega,by unfold cacheId;rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega)];omega⟩

def bank : Nat→Plot
  | 0=>copy 10 10
  | k+1=>bank k ⋈ₛ emitAt 10 (cacheId k) ⋈ₛ inc 10

def unbank : Nat→Plot
  | 0=>copy 10 10
  | k+1=>dec 10 ⋈ₛ read (cacheId k) 10 ⋈ₛ unbank k

theorem toBank (s:Slots) (low:26<s 10) (k:Nat) :
    ∃u, Paint (bank k) s u (2*k+1) ∧ u 10=s 10+k ∧ (∀j<k,u (s 10+j)=s (cacheId j)) ∧
      ∀i,i≠10→(i<s 10 ∨ s 10+k≤i)→u i=s i:=by
  induction k with
  | zero=>exact ⟨s,nop s 10,rfl,by simp,fun _ _ _=>rfl⟩
  | succ k ih=>
    obtain ⟨x,h,atP,saved,keep⟩:=ih
    have small:=range k
    let y:=write x (x 10) (x (cacheId k))
    let z:=write y 10 (y 10+1)
    have push:Paint (emitAt 10 (cacheId k)) x y 1:=.act _ _
    have step:Paint (inc 10) y z 1:=.act _ _
    refine ⟨z,(h.join (push.join step)).le (by omega),?_,?_,?_⟩
    · simp [z,y,write,show 10≠x 10 by omega];omega
    · intro j hj
      by_cases last:j=k
      · subst j
        simp [z,y,write,atP,show s 10+k≠10 by omega,keep _ (show cacheId k≠10 by omega) (.inl (by omega))]
      simp [z,y,write,show s 10+j≠10 by omega,show s 10+j≠x 10 by omega,saved _ (show j<k by omega)]
    intro i ne off
    simp [z,y,write,ne,show i≠x 10 by omega,keep i ne (by omega)]

theorem ofBank (s:Slots) (base:s 10=a+k) (low:26<a) (num:k≤7) :
    ∃u, Paint (unbank k) s u (2*k+1) ∧ u 10=a ∧ (∀j<k,u (cacheId j)=s (a+j)) ∧
      ∀i,i≠10→(∀j<k,i≠cacheId j)→u i=s i:=by
  induction k generalizing s with
  | zero=>exact ⟨s,nop s 10,base,by simp,fun _ _ _=>rfl⟩
  | succ k ih=>
    have small:=range k
    let x:=write s 10 (s 10-1)
    let y:=write x (cacheId k) (x (x 10))
    have pop:Paint (dec 10) s x 1:=.act _ _
    have rd:Paint (read (cacheId k) 10) x y 1:=.act _ _
    have back:x 10=a+k:=by simp [x,write,base]
    have eq:y 10=a+k:=by simp [y,write,show 10≠cacheId k by omega,back]
    obtain ⟨z,h,atP,prior,keep⟩:=ih y eq (by omega)
    refine ⟨z,(pop.join (rd.join h)).le (by omega),atP,?_,?_⟩
    · intro j hj
      by_cases last:j=k
      · subst j
        have ne:∀j<k,cacheId k≠cacheId j:=by
          intro j lt
          unfold cacheId
          repeat (first | omega | split)
        rw [keep _ (by omega) ne]
        simp [y,write,x,base,show a+k≠10 by omega]
      rw [prior j (by omega)]
      simp [y,x,write,show a+j≠cacheId k by omega,show a+j≠10 by omega]
    intro i ne away
    rw [keep _ ne (fun j h=>away j (by omega))]
    simp [y,x,write,ne,away k (by omega)]

#print axioms ofBank
#print axioms toBank
end WordAudit.Foreign.Weave
