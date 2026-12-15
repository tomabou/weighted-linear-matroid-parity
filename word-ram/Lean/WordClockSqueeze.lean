import WordClockPadding
import WordAuditPaper
import WordAuditStroke

namespace WordAudit.Clock.Squeeze
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 600000
set_option maxRecDepth 2400
variable {s u:Slots} {i j q p k:Nat} {xs:List Nat} {name:Nat→Nat}

def writeNew:=emitAt 8 10 ⋈ₛ inc 8
def check:=Plot.test 9 10 (.test 10 9 (copy 8 8) writeNew) writeNew
def part:=read 10 6 ⋈ₛ check ⋈ₛ copy 9 10 ⋈ₛ inc 6
def pass:=Plot.loop 6 7 part
def machine:=copy 6 13 ⋈ₛ copy 7 14 ⋈ₛ copy 8 13 ⋈ₛ clear 9 ⋈ₛ pass

def fresh (s:Slots) := write (write s (s 8) (s 10)) 8 (s 8+1)
def choose (s:Slots) := if s 10=s 9 then s else fresh s

theorem emit_new (h:10<s 8): Paint writeNew s (fresh s) 2:=by
  let a:=write s (s 8) (s 10)
  have y:Paint (emitAt 8 10) s a 1:=.act _ _
  have k:s 8=a 8:=by simp [a,write,show 8≠s 8 by omega]
  have z:Paint (inc 8) a (fresh s) 1:=by
    change Paint _ _ (write a 8 (s 8+1)) _
    rw [k]
    exact .act _ _
  exact y.join z

theorem choose_run (h:10<s 8):Paint check s (choose s) 6:=by
  unfold choose
  split
  next eq=>
    have e:Paint (copy 8 8) s s 1:=by
      have h:=Paint.act s (.mov (.reg 8) (.reg 8))
      have same:action s (.mov (.reg 8) (.reg 8))=s:=by
        funext i;by_cases hi:i=8 <;>simp [action,write,Foreign.Weave.target,result,port,hi]
      rw [same] at h
      exact h
    exact (Paint.branch_yes (i:=9) (j:=10) (d':=writeNew) (by omega)
      (Paint.branch_yes (i:=10) (j:=9) (d':=writeNew) (by omega) e)).le (by decide)
  next ne=>
    by_cases lt:s 10<s 9
    · exact (Paint.branch_no (i:=9) (j:=10) (c':=.test 10 9 (copy 8 8) writeNew) lt
        (emit_new h)).le (by decide)
    exact (Paint.branch_yes (i:=9) (j:=10) (d':=writeNew) (by omega)
      (Paint.branch_no (i:=10) (j:=9) (c':=copy 8 8) (by omega) (emit_new h))).le (by decide)

def safe (i:Nat):=i<6 ∨ 10<i

theorem once (h:10<s 8) (readAt:s (s 6)=j) :
    ∃t,Paint part s t 9 ∧ t 6=s 6+1 ∧ t 7=s 7 ∧ t 9=j ∧
      (if j=s 9 then t 8=s 8 else t 8=s 8+1 ∧ t (s 8)=j) ∧
      (∀i,safe i→(i≠s 8 ∨ j=s 9)→t i=s i):=by
  let a:=write s 10 j
  have e1:Paint (read 10 6) s a 1:=by unfold a;rw [←readAt];exact .act _ _
  let y:=choose a
  have a8:a 8=s 8:=by simp [a,write]
  have e2:Paint check a y 6:=choose_run (by omega)
  have y10:y 10=j:=by simp [y,choose,a,fresh,write];split <;>simp [write,show 10≠s 8 by omega]
  have y6:y 6=s 6:=by simp [y,choose,a,fresh,write];split <;>simp [write,show 6≠s 8 by omega]
  have y7:y 7=s 7:=by simp [y,choose,a,fresh,write];split <;>simp [write,show 7≠s 8 by omega]
  let z:=write y 9 j
  let t:=write z 6 (s 6+1)
  have e3:Paint (copy 9 10) y z 1:=by unfold z;rw [←y10];exact .act _ _
  have e4:Paint (inc 6) z t 1:=by
    have z6:z 6=s 6:=by simp [z,write,y6]
    unfold t;rw [←z6];exact .act _ _
  refine ⟨t,e1.join (e2.join (e3.join e4)),by simp [t,write],by simp [t,z,write,y7],by simp [t,z,write],?_,?_⟩
  · by_cases eq:j=s 9
    · simp [t,z,y,choose,a,write,eq]
    simp [t,z,y,choose,a,fresh,write,eq,show s 8≠6 by omega,show s 8≠9 by omega,show s 8≠8 by omega]
  intro i ok keep
  unfold safe at ok
  have v:t i=y i:=by simp [t,z,write,show i≠6 by omega,show i≠9 by omega]
  rw [v]
  by_cases eq:j=s 9
  · simp [y,choose,a,write,eq,show i≠10 by omega]
  simp [y,choose,a,write,eq,fresh,keep.resolve_right eq,show i≠8 by omega,show i≠10 by omega]


def row (s:Slots) (p:Nat) (name:Nat→Nat) (xs:List Nat):=∀d i,xs[d]?=some i→s (p+d)=name i

theorem sweep (xs:List Nat) (low:10<s 8) (gap:s 8≤s 6) (hi:s 6+xs.length=s 7)
    (r:row s (s 6) name xs):
    ∃t,Paint pass s t (11*xs.length+1) ∧ t 6=s 7 ∧
      t 8=s 8+(trim name (s 9) xs).length ∧ row t (s 8) name (trim name (s 9) xs) ∧
      ∀i,safe i→(i<s 8 ∨ s 7≤i)→t i=s i:=by
  induction xs generalizing s with
  | nil=>
    refine ⟨s,⟨_,.done (by simpa using Nat.le_of_eq hi.symm),by decide⟩,by simpa using hi,by simp [trim],?_,fun _ _ _=>rfl⟩
    intro d i m;simp [trim] at m
  | cons j xs ih=>
    rw [List.length_cons] at hi
    obtain ⟨y,e,a,b,c,z,keep⟩:=once low (j:=name j) (r 0 j rfl)
    have k:s 8≤y 8 ∧ y 8≤s 8+1:=by split at z <;>omega
    have tail:row y (y 6) name xs:=by
      intro d i hit
      have v:=r (d+1) i (by simpa using hit)
      rw [a,show s 6+1+d=s 6+(d+1) by omega,keep _ (.inr (by omega)) (.inl (by omega)),v]
    obtain ⟨t,f,h₁,h₂,o,kept⟩:=ih (by omega) (by omega) (by omega) tail
    rw [List.length_cons]
    refine ⟨t,(Paint.more (i:=6) (j:=7) (by omega) e f).le (by omega),h₁.trans b,?_,?_,?_⟩
    · rw [h₂,c,trim]
      split
      next eq=>rw [ite_eq_left eq] at z;rw [eq,z]
      next ne=>rw [ite_eq_right ne] at z;rw [List.length_cons,z.1];omega
    · rw [c] at o
      rw [trim]
      split
      next eq=>rw [ite_eq_left eq] at z;rw [eq,z] at o;exact o
      next ne=>
        rw [ite_eq_right ne] at z
        intro d i hit
        cases d with
        | zero=>
          have v:j=i:=by simpa using hit
          rw [Nat.add_zero,kept _ (.inr low) (.inl (by omega)),z.2,v]
        | succ d=>
          rw [show s 8+d.succ=y 8+d by omega]
          exact o d i (by simpa using hit)
    intro i si outside
    rw [kept _ si (by omega),keep _ si (.inl (by omega))]

#print axioms sweep
end WordAudit.Clock.Squeeze
