import WordAuditPaper
import WordAuditStroke
namespace WordAudit.Clock.Template
open WordRAM WordRAM.Native WordRAM.Ordinary
open WordAudit.Foreign.Weave
open Probe (index Lines)
set_option maxHeartbeats 900000
set_option maxRecDepth 4400
variable {b f pc n D N i j k:Nat} {s t:Slots}
    {F:Type} [Lean.Grind.Field F] [DecidableEq F] {C:Codec F f} {I:InputROM b f}
    {prog:List Code} {σ τ υ:State b f} {H:File b}
    {up lane:Bool} {a d:Nat}


def grow := copy 8 4 ⋈ₛ add 4 8 ⋈ₛ inc 18
def repeatGrow := Plot.loop 18 14 grow

theorem next (s:Slots):
    ∃t, Paint grow s t (4*s 4+4) ∧ t 4=s 4*2 ∧ t 18=s 18+1 ∧
    ∀i,i≠4 → i≠8 → i≠9 → i≠18 → t i=s i:=by
  let a:=write s 8 (s 4)
  have g:Paint (copy 8 4) s a 1:=.act _ _
  obtain ⟨u,r,l,_,m⟩:=addition (i:=4) (j:=8) a (by decide) (by decide) (by decide)
  have h:Paint (inc 18) u (write u 18 (u 18+1)) 1:=.act _ _
  have a4:a 4=s 4:=rfl
  have a8:a 8=s 4:=rfl
  have m18:u 18=s 18:=m _ (by decide) (by decide)
  rw [a8] at r
  refine ⟨_,(g.join (r.join h)).le (by omega),?_,?_,?_⟩
  · simp [write];omega
  · simp [write,m18]
  intro i i4 i8 i9 i18
  simp [write,i18,m i i4 i9,a,i8]

theorem series (s:Slots) (k:Nat) (limit:s 18+k=s 14):
    ∃t, Paint repeatGrow s t (4*s 4*2^k-4*s 4+6*k+1) ∧ t 4=s 4*2^k ∧
    ∀i,i≠4 → i≠8 → i≠9 → i≠18 → t i=s i:=by
  induction k generalizing s with
  | zero=>exact ⟨s,⟨_,.done (by omega),by omega⟩,by simp,fun _ _ _ _ _=>rfl⟩
  | succ k ih=>
    obtain ⟨u,g,h,e,kp⟩:=next s
    have v:u 14=s 14:=kp _ (by decide) (by decide) (by decide) (by decide)
    obtain ⟨t,m,z,r⟩:=ih u (by omega)
    have pos:4*u 4≤4*u 4*2^k:=Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
    rw [Nat.pow_succ]
    refine ⟨t,(Paint.more (i:=18) (j:=14) (by omega) g m).le ?_,?_,
      fun i i4 i8 i9 i18=>(r i i4 i8 i9 i18).trans (kp i i4 i8 i9 i18)⟩
    · have eq:4*s 4*(2^k*2)=4*u 4*2^k:=by rw [h,Nat.mul_comm (2^k),←Nat.mul_assoc (4*s 4),Nat.mul_assoc 4 (s 4) 2]
      rw [eq];omega
    rw [z,h,Nat.mul_assoc,Nat.mul_comm 2]


def setup := clear 4 ⋈ₛ inc 4 ⋈ₛ inc 4 ⋈ₛ inc 4 ⋈ₛ inc 4 ⋈ₛ inc 4 ⋈ₛ inc 4 ⋈ₛ inc 4 ⋈ₛ inc 4 ⋈ₛ inc 4 ⋈ₛ clear 18
def power := setup ⋈ₛ repeatGrow

theorem scale (s:Slots):
    ∃t, Paint power s t (36*2^(s 14)+6*s 14+12) ∧ t 4=9*2^(s 14) ∧
    ∀i,i≠4 → i≠8 → i≠9 → i≠18 → t i=s i:=by
  let a:=write (write s 4 9) 18 0
  have init:Paint setup s a 11:=by
    have h:= Draw.join (Draw.op s (.zero 4)) (Draw.join (Draw.op _ (.inc 4)) (Draw.join (Draw.op _ (.inc 4)) (Draw.join (Draw.op _ (.inc 4)) (Draw.join (Draw.op _ (.inc 4)) (Draw.join (Draw.op _ (.inc 4)) (Draw.join (Draw.op _ (.inc 4)) (Draw.join (Draw.op _ (.inc 4)) (Draw.join (Draw.op _ (.inc 4)) (Draw.join (Draw.op _ (.inc 4)) (Draw.op _ (.zero 18)))))))))))
    refine ⟨11,?_,by decide⟩
    suffices eq:a=action (action (action (action (action (action (action (action (action (action (action (s) (.zero 4)) (.inc 4)) (.inc 4)) (.inc 4)) (.inc 4)) (.inc 4)) (.inc 4)) (.inc 4)) (.inc 4)) (.inc 4)) (.zero 18) by rw [eq]; exact h
    funext i;by_cases f:i=4<;>by_cases g:i=18<;>
      simp [a,action,result,Foreign.Weave.target,write,f,g]
  obtain ⟨u,r,l,g⟩:=series a (s 14) (by simp [a,write])
  have a4:a 4=9:=rfl
  rw [a4] at r l
  refine ⟨u,(init.join r).le (by omega),l,?_⟩
  intro i v q j h
  rw [g i v q j h]
  simp [a,write,v,h]

#print axioms scale
end WordAudit.Clock.Template
