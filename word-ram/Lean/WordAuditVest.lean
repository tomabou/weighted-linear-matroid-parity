import WordAuditBoot
import WordAuditArmor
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

variable {F:Type} [Field F] [DecidableEq F] {C:Codec F w} {I:InputROM b w}
    {σ τ υ:State b w} {H:File b} {prog:List Code} {charge slots:Nat}

open FiveIndexCost (depth)

def descend := shield 8 ⋈ₛ copy 1 16 ⋈ₛ prime
def ascend := copy 10 23 ⋈ₛ uncover 8

def Cloth (t:Slots) (a g:Nat) :=
  Laid t (a+8) (root g (a+8)) (firstAt g (a+8)) (nextAt g (a+8)) (depth (6*g)) (len g)

theorem down (space:Space b (stopAt g (a+8)) (a+8) (root g (a+8)) (firstAt g (a+8))
      (nextAt g (a+8)) (depth (6*g)) (len g))
    (pos:0<g) (lo:26<a) (base:s 10=a) (src:s 16=g) :
    ∃v,Paint descend s v (18+budget g) ∧ Cloth v a g ∧
      (∀j<8,v (a+j)=s (portNo j)) ∧
      ∀i,26<i→(i<a ∨ a+8+800*g≤i)→v i=s i := by
  obtain ⟨x,save,after,cells,safe⟩:=lower s (by omega) 8
  let y:=write x 1 (x 16)
  have cp:Paint (copy 1 16) x y 1:=.act _ _
  have arg:y 1=g:=(safe 16 (by decide) (.inl (by omega))).trans src
  have pointer:y 10=a+8:=after.trans (by rw [base])
  obtain ⟨t,run,n,d,keep⟩:=computed arg pos
  obtain ⟨u,setup',ready,quiet⟩:=arranged ((keep 10 (by decide) (by decide)).trans pointer) n d pos
  obtain ⟨v,body,done,back⟩:=first ready space.low space.left space.right space.room space.storage space.exactN
  obtain ⟨le,lt⟩:=exact_size pos
  have bound:=charge_bound pos le lt
  have square:g≤g*g:=by simpa using Nat.mul_le_mul_left g pos
  have exec:Paint descend s v (18+budget g):=
    (save.join (cp.join (run.join (setup'.join body)))).le (by unfold budget;omega)
  have unchanged (i:Nat) (hi:26<i) (off:i<a+8 ∨ a+8+800*g≤i):v i=x i:=by
    have side:i<a+8∨stopAt g (a+8)≤i:=by unfold stopAt root;omega
    rw [back i hi side,quiet i hi,keep i (by omega) (by omega)]
    simp [y,write,show i≠1 by omega]
  refine ⟨v,exec,done,?_,?_⟩
  · intro j hj
    rw [unchanged _ (by omega) (by omega),←base,cells _ hj]
  intro i hi off
  exact (unchanged i hi (by omega)).trans (safe i (by omega) (by omega))

theorem up (lo:26<a) (ready:Cloth t' a g) (stack:∀j<8,t' (a+j)=s (portNo j)) :
    ∃v,Paint ascend t' v 18 ∧
      (∀i,i<7 ∨ i=9→v i=s i) ∧
      (∀i,i=8 ∨ 10<i→v i=t' i) := by
  let y:=write t' 10 (t' 23)
  have cp:Paint (copy 10 23) t' y 1:=.act _ _
  have eq:y 10=a+8:=ready.frozen
  obtain ⟨v,pop,_,rest,keep⟩:=upper y eq lo (by decide)
  refine ⟨v,cp.join pop,?_,?_⟩
  · intro i hi
    have len:∃j<8,portNo j=i:=by
      rcases hi with h|h
      · exact ⟨i,by omega,by simp [portNo,h]⟩
      exact ⟨7,by decide,h.symm⟩
    obtain ⟨j,hj,rfl⟩:=len
    rw [rest j hj]
    simp [y,write,show a+j≠10 by omega,stack j hj]
  intro i hi
  have ne:∀j<8,i≠portNo j:=by intro j hj;unfold portNo;split<;>omega
  rw [keep i (by omega) ne]
  simp [y,write,show i≠10 by omega]

#print axioms down
#print axioms up
end WordAudit.Foreign.Weave
