import WordAuditWalk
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

def copyDeck := copy 7 25 ⋈ₛ clear 10 ⋈ₛ fetch ⋈ₛ copy 24 7

def Safe (i:Nat) := Quiet i ∧ i≠24
variable {order:Nat} {name:Nat→Nat}

theorem copy_run (cat:Catalog s order p name xs)
    (src:s 26=order) (dst:s 25=p) (length:s 24=xs.length) :
    ∃v,Paint copyDeck s v (11*xs.length+4) ∧
      v 25=p ∧ v 24=p+xs.length ∧ (∀j i,xs[j]?=some i→v (p+j)=name i) ∧
      ∀i,Safe i→(i<p ∨ p+xs.length≤i)→v i=s i:=by
  have lo:26<p:=by have:=cat.lo;have:=cat.upper;omega
  let r:=write s 7 (s 25)
  let y:=write r 10 0
  have cp:Paint (copy 7 25) s r 1:=.act _ _
  have cl:Paint (clear 10) r y 1:=.act _ _
  have h:Progress s y order p 0 name xs:=by
    refine ⟨src,dst,rfl,fun _ bad=>False.elim (by omega),?_⟩
    intro i ok _
    simp [y,r,write,ok.1,ok.2.1]
  obtain ⟨t,ev,endAt⟩:=walk cat length h (Nat.zero_add xs.length)
  let v:=write t 24 (t 7)
  have last:Paint (copy 24 7) t v 1:=.act _ _
  refine ⟨v,(cp.join (cl.join (ev.join last))).le (by omega),?_,endAt.dest,?_,?_⟩
  · exact (endAt.quiet 25 (by unfold Quiet;decide) (.inl (by omega))).trans dst
  · intro j i hit
    have lt:j<xs.length:=(List.getElem?_eq_some_iff.mp hit).choose
    simp [v,write,show p+j≠24 by omega,endAt.seen j lt i hit]
  intro i ok range
  simp [v,write,ok.2,endAt.quiet i ok.1 range]

#print axioms copy_run
end WordAudit.Foreign.Weave
