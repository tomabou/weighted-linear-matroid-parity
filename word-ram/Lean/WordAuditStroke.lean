import WordAuditDouble
import WordAuditEtch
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

/-- Arithmetic is explicitly unary here. Adding n consumes n increments
on the indicated register and n increments on scratch register 9. -/
def inc (i:Nat) := Plot.op (.inc i)
def dec (i:Nat) := Plot.op (.dec i)
def clear (i:Nat) := Plot.op (.zero i)
def copy (i j:Nat) := Plot.op (.mov (.reg i) (.reg j))
def read (i j:Nat) := Plot.op (.mov (.reg i) (.ptr j))
def emitAt (i j:Nat) := Plot.op (.mov (.ptr i) (.reg j))
def count (i j:Nat) := Plot.loop 9 j (inc i ⋈ₛ inc 9)
def add (i j:Nat) := clear 9 ⋈ₛ count i j

theorem Paint.more (lt:s i<s j) (body:Paint c' s t' n)
    (tail:Paint (.loop i j c') t' u' k) :
    Paint (.loop i j c') s u' (1+n+1+k) := by
  obtain ⟨_,l,u⟩:=body
  obtain ⟨_,r,v⟩:=tail
  exact ⟨_,.more lt l r,by omega⟩

theorem Paint.branch_yes (le:s i≤s j) (yes:Paint c' s t' n) :
    Paint (.test i j c' d') s t' (1+n) := by
  obtain ⟨_,l,u⟩:=yes
  exact ⟨_,.yes le l,by omega⟩

theorem Paint.branch_no (lt:s j<s i) (no:Paint d' s t' n) :
    Paint (.test i j c' d') s t' (1+n+1) := by
  obtain ⟨_,l,u⟩:=no
  exact ⟨_,.no lt l,by omega⟩

theorem unary (ne:i≠9) (nz:j≠9) (diff:i≠j) (steps:s 9+k=s j) :
    ∃t,Paint (count i j) s t (4*k+1) ∧ t i=s i+k ∧ t 9=s j ∧
      ∀v,v≠i→v≠9→t v=s v:=by
  induction k generalizing s with
  | zero=>exact ⟨s,⟨_,.done (by omega),by omega⟩,by omega,by omega,fun _ _ _=>rfl⟩
  | succ k ih=>
    let y:=write s i (s i+1)
    let z:=write y 9 (s 9+1)
    have inc₁:Paint (inc i) s y 1:=.act _ _
    have inc₂:Paint (inc 9) y z 1:=by
      have eq:s 9=y 9:=by simp [y,write,Ne.symm ne]
      unfold z;rw [eq];exact .act _ _
    have next:z 9+k=z j:=by simp [z,y,write,nz,Ne.symm diff];omega
    obtain ⟨t,run,atI,at9,kept⟩:=ih next
    refine ⟨t,(Paint.more (i:=9) (j:=j) (by omega) (inc₁.join inc₂) run).le (by omega),?_,?_,?_⟩
    · rw [atI];simp [z,y,write,ne];omega
    · rw [at9];simp [z,y,write,nz,Ne.symm diff]
    intro v x y'
    rw [kept _ x y']
    simp [z,y,write,x,y']

theorem addition (s:Slots) (ne:i≠9) (nz:j≠9) (diff:i≠j) :
    ∃t,Paint (add i j) s t (4*s j+2) ∧ t i=s i+s j ∧ t 9=s j ∧
      ∀v,v≠i→v≠9→t v=s v:=by
  let z:=write s 9 0
  obtain ⟨t,run,atI,at9,kept⟩:=unary (s:=z) (k:=s j) ne nz diff (by simp [z,write,nz])
  refine ⟨t,((Paint.act s (.zero 9)).join run).le (by omega),?_,?_,?_⟩
  · rw [atI];simp [z,write,ne]
  · rw [at9];simp [z,write,nz]
  intro v x y
  rw [kept _ x y]
  simp [z,write,y]

def stroke := Plot.test 8 2 (copy 8 8) (.test 8 3 (add 8 5) (add 8 4))
def word := read 8 6 ⋈ₛ stroke
def store := emitAt 7 8 ⋈ₛ inc 6 ⋈ₛ inc 7
def unit := word ⋈ₛ store
def scan := Plot.loop 6 19 unit

theorem apply_shift (s:Slots) (zero:s 2=0) :
    ∃t, Paint stroke s t (4*(s 4+s 5)+6) ∧ t 8=shift (s 3) (s 5) (s 4) (s 8) ∧
      ∀v,v≠8→v≠9→t v=s v:=by
  by_cases ez:s 8=0
  · have loop:Paint (copy 8 8) s s 1:=by
      have eq:action s (.mov (.reg 8) (.reg 8))=s:=by
        funext i;by_cases hi:i=8 <;>simp [action,write,target,result,port,hi]
      have e:=Paint.act s (.mov (.reg 8) (.reg 8))
      rw [eq] at e;exact e
    exact ⟨s,(Paint.branch_yes (i:=8) (j:=2) (d':=.test 8 3 (add 8 5) (add 8 4))
      (by omega) loop).le (by omega),by simp [shift,ez],fun _ _ _=>rfl⟩
  by_cases hi:s 8≤s 3
  · obtain ⟨t,run,after,_,kept⟩:=addition (i:=8) (j:=5) s (by decide) (by decide) (by decide)
    have lg:=Paint.branch_yes (d':=add 8 4) hi run
    exact ⟨t,(Paint.branch_no (i:=8) (j:=2) (c':=copy 8 8) (by omega) lg).le (by omega),
      by rw [after];simp [shift,hi,ez],kept⟩
  obtain ⟨t,run,after,_,kept⟩:=addition (i:=8) (j:=4) s (by decide) (by decide) (by decide)
  have lg:=Paint.branch_no (i:=8) (j:=3) (c':=add 8 5) (by omega) run
  exact ⟨t,(Paint.branch_no (i:=8) (j:=2) (c':=copy 8 8) (by omega) lg).le (by omega),
      by rw [after];simp [shift,hi,ez],kept⟩

theorem piece (s:Slots) (zero:s 2=0) (dest:26<s 7) :
    ∃t,Paint unit s t (4*(s 4+s 5)+10) ∧ t 6=s 6+1 ∧ t 7=s 7+1 ∧
      t (s 7)=shift (s 3) (s 5) (s 4) (s (s 6)) ∧
      ∀i,(i<6∨9<i)→i≠s 7→t i=s i := by
  let x:=write s 8 (s (s 6))
  have e:Paint (read 8 6) s x 1:=.act _ _
  obtain ⟨y,run,after,kept⟩:=apply_shift x zero
  let z:=write y (y 7) (y 8)
  have h6:y 6=s 6:=kept _ (by decide) (by decide)
  have h7:y 7=s 7:=kept _ (by decide) (by decide)
  let a:=write z 6 (z 6+1)
  let b:=write a 7 (a 7+1)
  have k:Paint store y b 3:=.join (.act _ _) (.join (.act _ _) (.act _ _))
  have joint:Paint unit s b (1+(4*(s 4+s 5)+6)+3):=(e.join run).join k
  refine ⟨b,joint.le (by omega),?_,?_,?_,?_⟩
  · simp [b,a,z,write,h7,h6,show 6≠s 7 by omega]
  · simp [b,a,z,write,h7,show 7≠s 7 by omega]
  · simp [b,a,z,write,h7,show s 7≠7 by omega,show s 7≠6 by omega,after,x]
  intro i outside ne
  have keep:=kept i (by omega) (by omega)
  simp [b,a,z,write,h7,ne,show i≠7 by omega,show i≠6 by omega,keep,x,show i≠8 by omega]

def Holds (s:Slots) (p:Nat) (xs:List Nat) := ∀i k,xs[i]?=some k→s (p+i)=k

theorem scan_copy (s:Slots) (zero:s 2=0) (lo:26<s 6) (split:s 19≤s 7)
    (endpt:s 6+xs.length=s 19) (src:Holds s (s 6) xs) :
    ∃t,Paint scan s t ((4*(s 4+s 5)+12)*xs.length+1) ∧
      t 6=s 19 ∧ t 7=s 7+xs.length ∧
      Holds t (s 7) (xs.map (shift (s 3) (s 5) (s 4))) ∧
      ∀i,(i<6∨9<i)→(i<s 7∨s 7+xs.length≤i)→t i=s i:=by
  induction xs generalizing s with
  | nil=>
    rw [List.length_nil] at endpt
    exact ⟨s,⟨_,.done (by omega),by simp⟩,by omega,rfl,by simp [Holds],fun _ _ _=>rfl⟩
  | cons x xs ih=>
    rw [List.length_cons] at endpt
    obtain ⟨y,run,a,b,h,keep⟩:=piece s zero (by omega)
    have u:y 19=s 19:=keep _ (by decide) (by omega)
    have old (i:Nat) (lt:i<6):y i=s i:=keep _ (.inl lt) (by omega)
    have left:Holds y (y 6) xs:=by
      intro i k hit
      have lt:i<xs.length:=(List.getElem?_eq_some_iff.mp hit).choose
      rw [a,keep _ (by omega) (by omega),Nat.add_assoc,Nat.add_comm 1 i]
      exact src (i+1) k hit
    obtain ⟨t,rest,g,l,m,f⟩:=ih y ((old 2 (by decide)).trans zero)
      (by omega) (by omega) (by omega) left
    rw [old 3 (by decide),old 4 (by decide),old 5 (by decide)] at m
    rw [old 4 (by decide),old 5 (by decide)] at rest
    have all:=Paint.more (i:=6) (j:=19) (by omega) run rest
    rw [List.length_cons]
    refine ⟨t,all.le (by rw [Nat.mul_succ];omega),by omega,by omega,?_,?_⟩
    · intro j k hit
      rw [List.map_cons] at hit
      cases j with
      | zero=>
        have eq:=Option.some.inj hit
        rw [Nat.add_zero,f _ (by omega) (by omega),h,show s (s 6)=x from src 0 x rfl]
        exact eq
      | succ j=>
        rw [show s 7+(j+1)=y 7+j by omega]
        exact m j k hit
    intro i hi off
    exact (f i hi (by omega)).trans (keep i hi (by omega))

#print axioms scan_copy
#print axioms apply_shift
end WordAudit.Foreign.Weave
