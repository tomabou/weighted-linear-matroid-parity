import WordAuditPaper
import WordAuditStroke
namespace WordAudit.Clock.Agenda
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 820000
set_option maxRecDepth 4200
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}

def shift (D N:Nat):=if 46*N≤D+11*N ∨ (D+16*N≤45*N ∧ 46*N≤D+42*N)
    then 45*N else 52*N

theorem separate (D N:Nat) (lo:3*N≤D) :
    45*N≤shift D N ∧ shift D N≤52*N ∧ shift D N+N≤D+53*N ∧
    (shift D N+N≤D+11*N ∨ D+16*N≤shift D N) ∧
    (shift D N+N≤D+42*N ∨ D+48*N≤shift D N):=by
  unfold shift;split <;>omega

namespace Selector
def many (i:Nat):Nat→Plot
  | 0=>copy i i
  | k+1=>inc i ⋈ₛ many i k
def jump (i k:Nat):=Plot.loop 22 19 (inc 22 ⋈ₛ many i k)
def advance (i k:Nat):=clear 22 ⋈ₛ jump i k

theorem repeats (s:Slots) (i k:Nat):
    ∃t,Paint (many i k) s t (k+1) ∧ t i=s i+k ∧ ∀j,j≠i→t j=s j:=by
  induction k generalizing s with
  | zero=>
    exact ⟨_,Paint.act s (.mov (.reg i) (.reg i)),by simp [action,Foreign.Weave.target,result,write,port],
      fun j ne=>by simp [action,Foreign.Weave.target,write,port,ne]⟩
  | succ k ih=>
    let y:=write s i (s i+1)
    have r:Paint (inc i) s y 1:=.act _ _
    obtain ⟨t,h,same,off⟩:=ih y
    refine ⟨t,(r.join h).le (by omega),?_,?_⟩
    · rw [same];simp [y,write];omega
    intro j ne;rw [off _ ne];simp [y,write,ne]

theorem iterate (i k:Nat) (i₁:i≠22) (i₂:i≠19) (e:s 22+n=s 19):
    ∃t,Paint (jump i k) s t ((k+4)*n+1) ∧ t i=s i+k*n ∧ ∀j,j≠i→j≠22→t j=s j:=by
  induction n generalizing s with
  | zero=>exact ⟨s,⟨_,.done (by omega),by simp⟩,by simp,fun _ _ _=>rfl⟩
  | succ n ih=>
    let z:=write s 22 (s 22+1)
    have r:Paint (inc 22) s z 1:=.act _ _
    obtain ⟨u,h,v,off⟩:=repeats z i k
    have p:u 22+n=u 19:=by rw [off 22 (Ne.symm i₁),off 19 (Ne.symm i₂)];simp [z,write];omega
    obtain ⟨t,w,y,same⟩:=ih p
    refine ⟨t,(Paint.more (i:=22) (j:=19) (by omega) (r.join h) w).le
      (by rw [Nat.mul_succ];omega),?_,?_⟩
    · rw [y,v,Nat.mul_succ];simp [z,write,i₁];omega
    intro j ne edge;rw [same j ne edge,off j ne];simp [z,write,edge]

theorem addMany (s:Slots) (i k:Nat) (i₁:i≠22) (i₂:i≠19):
    ∃t,Paint (advance i k) s t ((k+4)*s 19+2) ∧ t i=s i+k*s 19 ∧ ∀j,j≠i→j≠22→t j=s j:=by
  let z:=write s 22 0
  have r:Paint (clear 22) s z 1:=.act _ _
  have e:z 22+s 19=z 19:=by simp [z,write]
  obtain ⟨t,h,w,off⟩:=iterate i k i₁ i₂ e
  refine ⟨t,(r.join h).le (by omega),?_,?_⟩
  · rw [w];simp [z,write,i₁]
  intro j ne edge;rw [off j ne edge];simp [z,write,edge]

def load (i j k:Nat):=copy i j ⋈ₛ advance i k
theorem plus (s:Slots) (i j k:Nat) (i₁:i≠22) (i₂:i≠19):
    ∃t,Paint (load i j k) s t ((k+4)*s 19+3) ∧ t i=s j+k*s 19 ∧ ∀q,q≠i→q≠22→t q=s q:=by
  let z:=write s i (s j)
  have h:Paint (copy i j) s z 1:=.act _ _
  obtain ⟨t,v,r,p⟩:=addMany z i k i₁ i₂
  have z19:z 19=s 19:=by simp [z,write,Ne.symm i₂]
  rw [z19] at v r
  refine ⟨t,(h.join v).le (by omega),?_,?_⟩
  · rw [r];simp [z,write]
  intro q ne edge;rw [p _ ne edge];simp [z,write,ne]

#print axioms plus
end Selector
end WordAudit.Clock.Agenda
