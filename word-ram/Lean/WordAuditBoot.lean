import WordAuditShape
import WordAuditLayout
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

def prime := sizes ⋈ₛ setup ⋈ₛ program
def budget (g:Nat) := 704000*(g*g)

theorem room_for (pos:0<g) (lo:26<a) (limit:Small b (a+800*g)) :
    Space b (stopAt g a) a (root g a) (firstAt g a) (nextAt g a)
      (depth (6*g)) (len g) := by
  obtain ⟨le,lt⟩:=exact_size pos
  unfold nextAt firstAt stopAt root
  exact ⟨lo,by omega,by omega,Or.inl (by omega),
    ⟨limit.down (by omega),limit.down (by omega)⟩,by omega,by omega,rfl⟩

def Fresh (σ:State b w) (a g:Nat) :=
  Template σ a (root g a) (firstAt g a) (nextAt g a) (depth (6*g)) (len g)

theorem startup (pos:0<g) (lo:26<a) (base:index σ 10=a) (src:index σ 1=g)
    (L:Lines b pc (emit prime pc) prog) (start:σ.pc.val=pc)
    (size:Capped (index σ) slots) (sm:Small b (slots+budget g)) :
    ∃τ fee,Run C I prog ⟨σ,H⟩ (.step ⟨τ,H⟩) fee ∧ fee≤budget g ∧
      τ.pc.val=pc+width prime ∧ Fresh τ a g ∧
      (∀i,Small b i→26<i→(i<a∨a+800*g≤i)→index τ i=index σ i) ∧
      τ.data=σ.data ∧ τ.out=σ.out := by
  have square:g≤g*g:=by simpa using Nat.mul_le_mul_left g pos
  have room:Small b (a+800*g):=sm.down (by have:=size 10;unfold budget;omega)
  have space:=room_for pos lo room
  obtain ⟨s,run,n,d,keep⟩:=computed src pos
  obtain ⟨u,setup',ready,safe⟩:=arranged ((keep 10 (by decide) (by decide)).trans base) n d pos
  obtain ⟨v,body,done,back⟩:=first ready lo space.left space.right space.room space.storage space.exactN
  obtain ⟨le,lt⟩:=exact_size pos
  have bound:=charge_bound pos le lt
  have exec:Paint prime (index σ) v (budget g):=
    (run.join (setup'.join body)).le (by unfold budget;omega)
  have ok:Small b (peak prime):=room.down (by have small:peak prime≤23:=by decide
                                              omega)
  obtain ⟨τ,fee,path,afford,finish,state,eq,out⟩:=realize (C:=C) (I:=I) (H:=H) exec L ok start size sm
  refine ⟨τ,fee,path,afford,finish,shape space done state,?_,eq,out⟩
  intro i si hi off
  have side:i<a∨stopAt g a≤i:=by unfold stopAt root;omega
  exact (state i si).trans ((back i hi side).trans ((safe i hi).trans (keep i (by omega) (by omega))))

#print axioms startup
end WordAudit.Foreign.Weave
