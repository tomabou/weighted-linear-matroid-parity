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

def portNo (j:Nat) := if j<7 then j else 9

def shield : Nat→Plot
  | 0=>copy 10 10
  | k+1=>shield k ⋈ₛ emitAt 10 (portNo k) ⋈ₛ inc 10

def uncover : Nat→Plot
  | 0=>copy 10 10
  | k+1=>dec 10 ⋈ₛ read (portNo k) 10 ⋈ₛ uncover k

theorem lower (s:Slots) (low:26<s 10) (k:Nat) :
    ∃u, Paint (shield k) s u (2*k+1) ∧ u 10=s 10+k ∧ (∀j<k,u (s 10+j)=s (portNo j)) ∧
      ∀i,i≠10→(i<s 10 ∨ s 10+k≤i)→u i=s i:=by
  induction k with
  | zero=>exact ⟨s,nop s 10,rfl,by simp,fun _ _ _=>rfl⟩
  | succ k ih=>
    obtain ⟨x,h,atP,saved,keep⟩:=ih
    have small:portNo k<10:=by unfold portNo;split<;>omega
    let y:=write x (x 10) (x (portNo k))
    let z:=write y 10 (y 10+1)
    have push:Paint (emitAt 10 (portNo k)) x y 1:=.act _ _
    have step:Paint (inc 10) y z 1:=.act _ _
    refine ⟨z,(h.join (push.join step)).le (by omega),?_,?_,?_⟩
    · simp [z,y,write,show 10≠x 10 by omega];omega
    · intro j hj
      by_cases last:j=k
      · subst j
        simp [z,y,write,atP,show s 10+k≠10 by omega,keep _ (show portNo k≠10 by omega) (.inl (by omega))]
      simp [z,y,write,show s 10+j≠10 by omega,show s 10+j≠x 10 by omega,saved _ (show j<k by omega)]
    intro i ne off
    simp [z,y,write,ne,show i≠x 10 by omega,keep i ne (by omega)]

theorem upper (s:Slots) (base:s 10=a+k) (low:26<a) (num:k≤8) :
    ∃u, Paint (uncover k) s u (2*k+1) ∧ u 10=a ∧ (∀j<k,u (portNo j)=s (a+j)) ∧
      ∀i,i≠10→(∀j<k,i≠portNo j)→u i=s i:=by
  induction k generalizing s with
  | zero=>exact ⟨s,nop s 10,base,by simp,fun _ _ _=>rfl⟩
  | succ k ih=>
    have small:portNo k<10:=by unfold portNo;split<;>omega
    let x:=write s 10 (s 10-1)
    let y:=write x (portNo k) (x (x 10))
    have pop:Paint (dec 10) s x 1:=.act _ _
    have rd:Paint (read (portNo k) 10) x y 1:=.act _ _
    have back:x 10=a+k:=by simp [x,write,base]
    have eq:y 10=a+k:=by simp [y,write,show 10≠portNo k by omega,back]
    obtain ⟨z,h,atP,prior,keep⟩:=ih y eq (by omega)
    refine ⟨z,(pop.join (rd.join h)).le (by omega),atP,?_,?_⟩
    · intro j hj
      by_cases last:j=k
      · subst j
        have ne:∀j<k,portNo k≠portNo j:=by intro j lt;unfold portNo;split<;>split<;>omega
        rw [keep _ (by omega) ne]
        simp [y,write,x,base,show a+k≠10 by omega]
      rw [prior j (by omega)]
      simp [y,x,write,show a+j≠portNo k by omega,show a+j≠10 by omega]
    intro i ne away
    rw [keep _ ne (fun j h=>away j (by omega))]
    simp [y,x,write,ne,away k (by omega)]

#print axioms upper
#print axioms lower
end WordAudit.Foreign.Weave
