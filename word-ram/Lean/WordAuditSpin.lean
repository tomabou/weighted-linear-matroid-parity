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

/-- Flip left/right output roles and raise level by one. -/
def flip := copy 20 14 ⋈ₛ copy 14 15 ⋈ₛ copy 15 20 ⋈ₛ inc 17
def double (i:Nat) := copy 20 i ⋈ₛ add i 20
def adjust := double 4 ⋈ₛ double 5 ⋈ₛ inc 5 ⋈ₛ inc 5 ⋈ₛ inc 5 ⋈ₛ flip

theorem flip_go (s:Slots) :
    ∃t,Paint flip s t 4 ∧ t 14=s 15 ∧ t 15=s 14 ∧ t 17=s 17+1 ∧
      ∀v,v≠14→v≠15→v≠17→v≠20→t v=s v:=by
  let a:=write s 20 (s 14)
  let b:=write a 14 (a 15)
  let c:=write b 15 (b 20)
  let x:=write c 17 (c 17+1)
  have go:Paint flip s x 4:=.join (.act _ _) (.join (.act _ _) (.join (.act _ _) (.act _ _)))
  refine ⟨x,go,rfl,rfl,rfl,?_⟩
  intro v i j k l
  simp [x,c,b,a,write,i,j,k,l]

theorem twice (s:Slots) (idx:i=4∨i=5) :
    ∃t,Paint (double i) s t (4*s i+3) ∧ t i=2*s i ∧
      ∀v,v≠i→v≠9→v≠20→t v=s v:=by
  let a:=write s 20 (s i)
  have e:Paint (copy 20 i) s a 1:=.act _ _
  obtain ⟨t,go,after,_,kept⟩:=addition (i:=i) (j:=20) a (by omega) (by decide) (by omega)
  rw [show a 20=s i by simp [a,write]] at go after
  rw [show a i=s i by simp [a,write,show i≠20 by omega]] at after
  exact ⟨t,(e.join go).le (by omega),by omega,fun _ k j q=>(kept _ k j).trans (by simp [a,write,q])⟩

theorem advance (s:Slots) :
    ∃t,Paint adjust s t (4*(s 4+s 5)+13) ∧
      t 4=2*s 4 ∧ t 5=2*s 5+3 ∧ t 14=s 15 ∧ t 15=s 14 ∧ t 17=s 17+1 ∧
      ∀v,v≠4→v≠5→v≠9→v≠14→v≠15→v≠17→v≠20→t v=s v:=by
  obtain ⟨a,p,y,e⟩:=twice (i:=4) s (.inl rfl)
  obtain ⟨b,q,z,f⟩:=twice (i:=5) a (.inr rfl)
  rw [e 5 (by decide) (by decide) (by decide)] at q z
  let x:=write b 5 (b 5+1)
  let c:=write x 5 (x 5+1)
  let d:=write c 5 (c 5+1)
  obtain ⟨t,op,l,r,k,fr⟩:=flip_go d
  have same (i:Nat) (ne:i≠4) (nj:i≠5) (nk:i≠9) (nv:i≠20) : d i=s i:=by
    simp [d,c,x,write,nj,f _ nj nk nv,e _ ne nk nv]
  have tail:Paint (inc 5 ⋈ₛ inc 5 ⋈ₛ inc 5 ⋈ₛ flip) b t 7:=
    .join (.act b (.inc 5)) (.join (.act x (.inc 5)) (.join (.act c (.inc 5)) op))
  refine ⟨t,(p.join (q.join tail)).le (by omega),?_,?_,?_,?_,?_,?_⟩
  · exact (fr 4 (by decide) (by decide) (by decide) (by decide)).trans
      ((f _ (by decide) (by decide) (by decide)).trans y)
  · rw [fr 5 (by decide) (by decide) (by decide) (by decide)]
    change b 5+3=_
    omega
  · rw [l,same _ (by decide) (by decide) (by decide) (by decide)]
  · rw [r,same _ (by decide) (by decide) (by decide) (by decide)]
  · rw [k,same _ (by decide) (by decide) (by decide) (by decide)]
  intro i a b c l r m e
  exact (fr i l r m e).trans (same i a b c e)

#print axioms advance
end WordAudit.Foreign.Weave
