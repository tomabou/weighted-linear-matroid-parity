import WordAuditResident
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

abbrev Slots := Nat→Nat

def port (s:Slots) : Adr→Nat
  | .reg i=>i
  | .ptr i=>s i

def bound : Adr→Nat
  | .reg i=>i
  | .ptr i=>i

def write (s:Slots) (a v:Nat) : Slots := fun i=>if i=a then v else s i

inductive Atom where
  | zero (a:Nat)
  | mov (a u:Adr)
  | inc (a:Nat)
  | dec (a:Nat)

inductive Plot where
  | op (a:Atom)
  | join (c d:Plot)
  | loop (i j:Nat) (c:Plot)
  | test (i j:Nat) (c d:Plot)

infixr:60 " ⋈ₛ " => Plot.join

def target (s:Slots) : Atom→Nat
  | .mov a _=>port s a
  | .zero i|.inc i|.dec i=>i

def result (s:Slots) : Atom→Nat
  | .mov _ u=>s (port s u)
  | .inc i=>s i+1
  | .dec i=>s i-1
  | .zero _=>0

def limit : Atom→Nat
  | .mov a u=>max (bound a) (bound u)
  | .zero i|.inc i|.dec i=>i

def peak : Plot→Nat
  | .op o=>limit o
  | .join c d=>max (peak c) (peak d)
  | .loop i j c=>max (max i j) (peak c)
  | .test i j c d=>max (max i j) (max (peak c) (peak d))

def instr : Atom→Inst
  | .mov a u=>.mov a u
  | .zero i=>.lit (.reg i) 0
  | .inc i=>.inc (.reg i) (.reg i)
  | .dec i=>.dec (.reg i) (.reg i)

def action (s:Slots) (a:Atom) := write s (target s a) (result s a)

def width : Plot→Nat
  | .op _=>1
  | .join c d=>width c+width d
  | .loop _ _ c=>1+width c+1
  | .test _ _ c d=>1+width d+1+width c

def emit : Plot→Nat→List Code
  | .op o,_=>[.ordinary (instr o)]
  | .join c d,p=>emit c p++emit d (p+width c)
  | .loop i j c,p=>[.ordinary (.le (.reg j) (.reg i) (p+(1+width c+1)))]++
    (emit c (p+1)++[.ordinary (.jump p)])
  | .test i j c d,p=>[.ordinary (.le (.reg i) (.reg j) (p+(1+width d+1)))]++
    (emit d (p+1)++([.ordinary (.jump (p+(1+width d+1+width c)))]++emit c (p+(1+width d+1))))

inductive Draw : Plot→Slots→Slots→Nat→Prop
  | op (s:Slots) (a:Atom) : Draw (.op a) s (action s a) 1
  | join {s t u:Slots} {c d:Plot} {j k:Nat} :
      Draw c s t j→Draw d t u k→Draw (c ⋈ₛ d) s u (j+k)
  | done {s:Slots} {c:Plot} {i j:Nat} : s j≤s i→Draw (.loop i j c) s s 1
  | more {s t u:Slots} {c:Plot} {i j l k:Nat} :
      s i<s j→Draw c s t l→Draw (.loop i j c) t u k→Draw (.loop i j c) s u (1+l+1+k)
  | yes {s t:Slots} {c d:Plot} {i j l:Nat} :
      s i≤s j→Draw c s t l→Draw (.test i j c d) s t (1+l)
  | no {s t:Slots} {c d:Plot} {i j l:Nat} :
      s j<s i→Draw d s t l→Draw (.test i j c d) s t (1+l+1)

/-- Same code in all dimensions; only relocation target depends on pc. -/
theorem span (p:Plot) (pc:Nat) : (emit p pc).length=width p := by
  induction p generalizing pc <;> simp_all [emit,width] <;> omega

def Capped (s:Slots) (a:Nat) := ∀i,s i≤a

variable {s t' u':Slots} {c' d':Plot} {op:Atom}

theorem result_le (size:Capped s a) (o:Atom) : result s o≤a+1 := by
  cases o with
  | mov _ v=>exact Nat.le.step (size (port s v))
  | zero=>exact Nat.zero_le _
  | inc i=>exact Nat.succ_le_succ (size i)
  | dec i=>exact Nat.le.step (Nat.le_trans (Nat.sub_le _ _) (size i))

theorem Draw.boundary (ev:Draw c' s t' k) (start:Capped s a) : Capped t' (a+k) := by
  induction ev generalizing a with
  | op s o=>
    intro i
    unfold action write
    split
    · exact result_le start o
    exact Nat.le.step (start i)
  | join _ _ il ir=>rw [←Nat.add_assoc];exact ir (il start)
  | done=>exact fun i=>Nat.le.step (start i)
  | more _ _ _ il ir=>
    have h:=ir (il start)
    intro i;exact Nat.le_trans (h i) (by omega)
  | yes _ _ ih|no _ _ ih=>
    intro i;exact Nat.le_trans (ih start i) (by omega)

def Paint (c:Plot) (s t:Slots) (cap:Nat) := ∃k,Draw c s t k ∧ k≤cap

theorem Paint.join (l:Paint c' s t' i) (r:Paint d' t' u' j) :
    Paint (c' ⋈ₛ d') s u' (i+j) := by
  obtain ⟨_,a,h⟩:=l;obtain ⟨_,b,t⟩:=r
  exact ⟨_,.join a b,by omega⟩

theorem Paint.le (l:Paint c' s t' i) (e:i≤j) : Paint c' s t' j := by
  obtain ⟨_,a,h⟩:=l;exact ⟨_,a,by omega⟩

theorem Paint.act (s:Slots) (o:Atom) : Paint (.op o) s (action s o) 1 :=
  ⟨_,.op _ _,by decide⟩

#print axioms Draw.boundary
end WordAudit.Foreign.Weave
