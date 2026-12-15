import WordAuditScale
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

def sizes := clear 5 ⋈ₛ inc 5 ⋈ₛ copy 4 5 ⋈ₛ clear 18 ⋈ₛ times 5 1 12 ⋈ₛ stretch ⋈ₛ nextPower

def len (g:Nat) := 2^(depth (6*g))

theorem exact_size (pos:0<g) : len g≤48*g ∧ depth (6*g)≤len g := by
  have le:=Nat.log2_self_le (n:=2*(6*g)) (by omega)
  constructor
  · unfold len depth
    rw [Nat.pow_add]
    omega
  exact Nat.le_of_lt (Nat.lt_two_pow_self)

theorem computed (src:s 1=g) (pos:0<g) :
    ∃t,Paint sizes s t (800*g) ∧ t 4=len g ∧ t 18=depth (6*g) ∧
      ∀i,9<i→i≠18→t i=s i:=by
  let x:=write s 5 0
  let y:=write x 5 1
  let z:=write y 4 1
  let a:=write z 18 0
  have e:Paint (clear 5) s x 1:=.act _ _
  have e':Paint (inc 5) x y 1:=.act _ _
  have e'':Paint (copy 4 5) y z 1:=.act _ _
  have e''':Paint (clear 18) z a 1:=.act _ _
  obtain ⟨b,run,out,keep⟩:=scalar a (i:=5) (j:=1) (by decide) (by decide) (by decide) 12
  have ae:a 1=g:=src
  have eq:b 5=2*(6*g)+1:=by rw [out,ae,show a 5=1 by rfl];omega
  have init:b 4=2^0:=by rw [keep 4 (by decide) (by decide)];rfl
  have atD:b 18=0:=by rw [keep 18 (by decide) (by decide)];rfl
  let j:=(2*(6*g)).log2+1
  obtain ⟨c,tail,width,height,keep'⟩:=stretched (k:=j) eq init atD (by omega) (by simp [j])
  rw [Nat.zero_add] at width height tail
  obtain ⟨d,final,val,dep,safe⟩:=doubled c
  have up:2^j*2=len g:=by rw [←Nat.pow_succ];rfl
  have plus:j+1=depth (6*g):=rfl
  obtain ⟨le,lt⟩:=exact_size pos
  rw [ae] at run
  refine ⟨d,(e.join (e'.join (e''.join (e'''.join (run.join (tail.join final)))))).le
    (by omega),by rw [val,width,up],by rw [dep,height,plus],?_⟩
  intro i hi ne
  rw [safe i (by omega) (by omega) (by omega) ne,keep' i (by omega) (by omega) (by omega) ne,
    keep i (by omega) (by omega)]
  simp [a,z,y,x,write,ne,show i≠4 by omega,show i≠5 by omega]

#print axioms computed
end WordAudit.Foreign.Weave
