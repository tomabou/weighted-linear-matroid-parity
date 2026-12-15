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

/-- Two dereferences per source in the physical order tape.
After the two increments, the pointer addresses the physical name. -/
def tap : List Atom := [.mov (.reg 17) (.ptr 26),.inc 17,.inc 17,.mov (.reg 18) (.ptr 17),
  .mov (.ptr 7) (.reg 18),.inc 7,.inc 26,.inc 10]
def fetch := Plot.loop 10 24 (linear tap)

def Quiet (i:Nat) := i≠7 ∧ i≠10 ∧ i≠17 ∧ i≠18 ∧ i≠26

theorem tap_once (s:Slots) (base:26<s (s 26)+2) (dest:26<s 7) :
    let v:=feed s tap
    v 7=s 7+1 ∧ v 26=s 26+1 ∧ v 10=s 10+1 ∧ v (s 7)=s (s (s 26)+2) ∧
      ∀i,Quiet i→i≠s 7→v i=s i:=by
  let v:=feed s tap
  have rw2:s (s 26)+1+1≠17:=by omega
  have rw3:s 7≠7:=by omega
  have rw4:s 7≠26:=by omega
  have rw5:s 7≠10:=by omega
  simp only [tap,feed,action,result,target,port,write]
  simp [rw2,rw3,rw4,rw5,rw3.symm,rw4.symm,rw5.symm]
  intro i ok ne
  obtain ⟨a,b,c,d,e⟩:=ok
  simp [a,b,c,d,e,ne]

structure Catalog (s:Slots) (o p:Nat) (name:Nat→Nat) (xs:List Nat) : Prop where
  lo:26<o
  upper:o+xs.length≤p
  lookup:∀j i,xs[j]?=some i→26<s (o+j)+2 ∧ s (o+j)+2<p ∧ s (s (o+j)+2)=name i

structure Progress (s t:Slots) (o p j:Nat) (name:Nat→Nat) (xs:List Nat) : Prop where
  source:t 26=o+j
  dest:t 7=p+j
  count:t 10=j
  seen:∀k<j,∀i,xs[k]?=some i→t (p+k)=name i
  quiet:∀i,Quiet i→(i<p ∨ p+j≤i)→t i=s i

variable {name:Nat→Nat} {order:Nat}

theorem walk (cat:Catalog s order p name xs) (total:s 24=xs.length)
    (h:Progress s t' order p j name xs) (eq:j+k=xs.length) :
    ∃r,Paint fetch t' r (11*k+1) ∧ Progress s r order p xs.length name xs:=by
  induction k generalizing j t' with
  | zero=>
    rw [Nat.add_zero] at eq
    subst j
    have done:t' 24≤t' 10:=by rw [h.count,h.quiet 24 (by unfold Quiet;decide)
      (.inl (by have:=cat.lo;have:=cat.upper;omega)),total];omega
    exact ⟨t',⟨_,.done done,by omega⟩,h⟩
  | succ k ih=>
    have ⟨lo,hi,access⟩:=cat
    have lt:j<xs.length:=by omega
    let i:=xs[j]
    have hit:xs[j]?=some i:=List.getElem?_eq_getElem lt
    obtain ⟨base,lim,key⟩:=access j i hit
    have bound:=h.quiet (order+j) (by unfold Quiet;omega) (.inl (by omega))
    have a:=h.source
    have b:=h.dest
    have c:=h.count
    have go:t' 10<t' 24:=by rw [c,h.quiet 24 (by unfold Quiet;decide) (.inl (by omega)),total];omega
    have addr:t' (t' 26)=s (order+j):=by rw [a,bound]
    let v:=feed t' tap
    have run:Paint (linear tap) t' v 9:=linear_run _ _
    obtain ⟨d,e,f,new,old⟩:=tap_once t' (by omega) (by omega)
    have next:Progress s v order p (j+1) name xs:=by
      refine ⟨e.trans (by omega),d.trans (by omega),f.trans (by omega),?_,?_⟩
      · intro r hr z mem
        by_cases same:r=j
        · subst r
          have id:z=i:=Option.some.inj (mem.symm.trans hit)
          rw [id,←b]
          refine new.trans ?_
          rw [addr,h.quiet _ (by unfold Quiet;omega) (.inl lim),key]
        exact (old _ (by unfold Quiet;omega) (by omega)).trans (h.seen r (by omega) z mem)
      intro r q off
      exact (old r q (by omega)).trans (h.quiet r q (by omega))
    obtain ⟨r,pay,done⟩:=ih next (by omega)
    exact ⟨r,(Paint.more go run pay).le (by omega),done⟩

#print axioms walk
end WordAudit.Foreign.Weave
